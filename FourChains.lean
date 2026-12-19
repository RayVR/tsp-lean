import TwoLegShore
import ShoreGluing

/-!
# Four-thirds tour limit for four tight chains

A subtour point on `(A ⊕ B) ⊕ (C ⊕ D)` has tight suffix cuts on `A`, `B`, `C`, and `D`.
The cut between `A ⊕ B` and `C ⊕ D` has weight `2`.
Each shore gives an exact connected parity state law by `two_leg_shore_law`.
`RailBridge.path_law_glue_four_thirds` connects the two laws into a metric tour at each root.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

/-- Give a metric tour on `(A ⊕ B) ⊕ (C ⊕ D)` at each root `r`.
The tour cost is not more than `4 / 3` of the objective minus `1 / 3` of the cross sum
between `A ⊕ B` and `C ⊕ D`. -/
theorem four_chains_four_thirds {A B C D : Type}
    [Fintype A] [LinearOrder A] [OrderTop A]
    [Fintype B] [LinearOrder B] [OrderTop B]
    [Fintype C] [LinearOrder C] [OrderTop C]
    [Fintype D] [LinearOrder D] [OrderTop D]
    (r : (A ⊕ B) ⊕ (C ⊕ D))
    {x : ((A ⊕ B) ⊕ (C ⊕ D)) → ((A ⊕ B) ⊕ (C ⊕ D)) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (htA : ∀ a : A, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : A => a ≤ t).image (fun t => Sum.inl (Sum.inl t))) = 2)
    (htB : ∀ b : B, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : B => b ≤ t).image (fun t => Sum.inl (Sum.inr t))) = 2)
    (htC : ∀ k : C, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : C => k ≤ t).image (fun t => Sum.inr (Sum.inl t))) = 2)
    (htD : ∀ d : D, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : D => d ≤ t).image (fun t => Sum.inr (Sum.inr t))) = 2)
    (htAB : FractionalCuts.cutWeight x
      (Finset.univ.image (Sum.inl : A ⊕ B → (A ⊕ B) ⊕ (C ⊕ D))) = 2)
    {c : ((A ⊕ B) ⊕ (C ⊕ D)) → ((A ⊕ B) ⊕ (C ⊕ D)) → ℝ}
    (hsym : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ∑ u : A ⊕ B, ∑ v : C ⊕ D,
          x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) := by
  have hcomplL :
      (Finset.univ.image (Sum.inl : A ⊕ B → (A ⊕ B) ⊕ (C ⊕ D)))ᶜ =
        Finset.univ.image (Sum.inr : C ⊕ D → (A ⊕ B) ⊕ (C ⊕ D)) := by
    ext z
    cases z <;> simp
  have hcomplR :
      (Finset.univ.image (Sum.inr : C ⊕ D → (A ⊕ B) ⊕ (C ⊕ D)))ᶜ =
        Finset.univ.image (Sum.inl : A ⊕ B → (A ⊕ B) ⊕ (C ⊕ D)) := by
    ext z
    cases z <;> simp
  have htCD :
      FractionalCuts.cutWeight x
        (Finset.univ.image (Sum.inr : C ⊕ D → (A ⊕ B) ⊕ (C ⊕ D))) = 2 := by
    rw [← hcomplL, FractionalCuts.cutWeight_compl hx.symm, htAB]
  obtain ⟨I, hI, μ, gU, aU, bU, hμ0, hμ1, hparU, hconnU, hmargU, hcostU⟩ :=
    two_leg_shore_law hx (Sum.inl : A ⊕ B → (A ⊕ B) ⊕ (C ⊕ D)) Sum.inl_injective htA htB htAB
  obtain ⟨J, hJ, ν, gV, aV, bV, hν0, hν1, hparV, hconnV, hmargV, hcostV⟩ :=
    two_leg_shore_law hx (Sum.inr : C ⊕ D → (A ⊕ B) ⊕ (C ⊕ D)) Sum.inr_injective htC htD htCD
  letI : Fintype I := hI
  letI : Fintype J := hJ
  have hrows : ∀ u : A ⊕ B,
      (∑ v : C ⊕ D, x (Sum.inl u) (Sum.inr v)) = RailBridge.expectedEndpoint μ aU bU u := by
    intro u
    rw [hmargU u, hcomplL, sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hcols : ∀ v : C ⊕ D,
      (∑ u : A ⊕ B, x (Sum.inl u) (Sum.inr v)) = RailBridge.expectedEndpoint ν aV bV v := by
    intro v
    rw [hmargV v, hcomplR, sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    exact sum_congr rfl fun u _ => hx.symm (Sum.inl u) (Sum.inr v)
  have hU :
      (∑ i : I, μ i * ∑ e, c (Sum.inl (gU i e).1) (Sum.inl (gU i e).2)) ≤
        FractionalCuts.objective (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
          (fun u₁ u₂ => x (Sum.inl u₁) (Sum.inl u₂)) :=
    (hcostU (fun u₁ u₂ => c (Sum.inl u₁) (Sum.inl u₂))
      (fun u₁ u₂ => hsym (Sum.inl u₁) (Sum.inl u₂))
      (fun u => h0 (Sum.inl u))).le
  have hV :
      (∑ j : J, ν j * ∑ e, c (Sum.inr (gV j e).1) (Sum.inr (gV j e).2)) ≤
        FractionalCuts.objective (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
          (fun v₁ v₂ => x (Sum.inr v₁) (Sum.inr v₂)) :=
    (hcostV (fun v₁ v₂ => c (Sum.inr v₁) (Sum.inr v₂))
      (fun v₁ v₂ => hsym (Sum.inr v₁) (Sum.inr v₂))
      (fun v => h0 (Sum.inr v))).le
  exact RailBridge.path_law_glue_four_thirds r hx.symm μ gU aU bU ν gV aV bV
    hμ0 hμ1 hν0 hν1 hparU hconnU hparV hconnV hx.nonneg hrows hcols hsym h0 htri hU hV

/-- Give a strict `4 / 3` tour limit on `(A ⊕ B) ⊕ (C ⊕ D)` when distinct cities have
positive distance. -/
theorem four_chains_four_thirds_strict {A B C D : Type}
    [Fintype A] [LinearOrder A] [OrderTop A]
    [Fintype B] [LinearOrder B] [OrderTop B]
    [Fintype C] [LinearOrder C] [OrderTop C]
    [Fintype D] [LinearOrder D] [OrderTop D]
    (r : (A ⊕ B) ⊕ (C ⊕ D))
    {x : ((A ⊕ B) ⊕ (C ⊕ D)) → ((A ⊕ B) ⊕ (C ⊕ D)) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (htA : ∀ a : A, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : A => a ≤ t).image (fun t => Sum.inl (Sum.inl t))) = 2)
    (htB : ∀ b : B, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : B => b ≤ t).image (fun t => Sum.inl (Sum.inr t))) = 2)
    (htC : ∀ k : C, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : C => k ≤ t).image (fun t => Sum.inr (Sum.inl t))) = 2)
    (htD : ∀ d : D, FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : D => d ≤ t).image (fun t => Sum.inr (Sum.inr t))) = 2)
    (htAB : FractionalCuts.cutWeight x
      (Finset.univ.image (Sum.inl : A ⊕ B → (A ⊕ B) ⊕ (C ⊕ D))) = 2)
    {c : ((A ⊕ B) ⊕ (C ⊕ D)) → ((A ⊕ B) ⊕ (C ⊕ D)) → ℝ}
    (hsym : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hpos : ∀ u v, u ≠ v → 0 < c u v) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r < (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  obtain ⟨l, hl, hcost⟩ := four_chains_four_thirds r hx htA htB htC htD htAB hsym h0 htri
  have hcut : (∑ u : A ⊕ B, ∑ v : C ⊕ D, x (Sum.inl u) (Sum.inr v)) = 2 := by
    rw [← RailBridge.cutWeight_inl x]
    exact htAB
  have hex : ∃ u : A ⊕ B, ∃ v : C ⊕ D, 0 < x (Sum.inl u) (Sum.inr v) := by
    by_contra h
    push_neg at h
    have hzero : (∑ u : A ⊕ B, ∑ v : C ⊕ D, x (Sum.inl u) (Sum.inr v)) = 0 :=
      sum_eq_zero fun u _ => sum_eq_zero fun v _ =>
        le_antisymm (h u v) (hx.nonneg (Sum.inl u) (Sum.inr v))
    linarith
  obtain ⟨u₀, v₀, hxv⟩ := hex
  have hterm_nonneg : ∀ (u : A ⊕ B) (v : C ⊕ D),
      0 ≤ x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) := fun u v =>
    mul_nonneg (hx.nonneg (Sum.inl u) (Sum.inr v)) (le_of_lt (hpos _ _ Sum.inl_ne_inr))
  have hcross_pos :
      0 < ∑ u : A ⊕ B, ∑ v : C ⊕ D, x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) := by
    have hterm_pos : 0 < x (Sum.inl u₀) (Sum.inr v₀) * c (Sum.inl u₀) (Sum.inr v₀) :=
      mul_pos hxv (hpos _ _ Sum.inl_ne_inr)
    have hinner :
        x (Sum.inl u₀) (Sum.inr v₀) * c (Sum.inl u₀) (Sum.inr v₀) ≤
          ∑ v : C ⊕ D, x (Sum.inl u₀) (Sum.inr v) * c (Sum.inl u₀) (Sum.inr v) :=
      single_le_sum (fun v _ => hterm_nonneg u₀ v) (mem_univ v₀)
    have houter :
        (∑ v : C ⊕ D, x (Sum.inl u₀) (Sum.inr v) * c (Sum.inl u₀) (Sum.inr v)) ≤
          ∑ u : A ⊕ B, ∑ v : C ⊕ D, x (Sum.inl u) (Sum.inr v) * c (Sum.inl u) (Sum.inr v) :=
      single_le_sum (fun u _ => sum_nonneg fun v _ => hterm_nonneg u v) (mem_univ u₀)
    linarith
  exact ⟨l, hl, by linarith⟩

#print axioms four_chains_four_thirds
#print axioms four_chains_four_thirds_strict

end

end TightChain
