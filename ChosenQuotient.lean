import QuotientRatio

/-!
# Metric bounds from one chosen quotient tree

A tight shore requires only one recursive decomposition into tight children.
Each split selects one atomic tight quotient.
Its block graph obeys `QuotientCuts` and has no `Obstruction`.
One valid root gives the metric bound of `4 / 3`.
All valid roots give the smaller finite bound.
-/
namespace CutParityLaw

open Finset RailBridge FractionalCuts TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A tight set has a recursive decomposition into tight quotients with no `Obstruction`. -/
inductive Chosen (x : V → V → ℝ) : Finset V → Prop where
  | single (v : V) : Chosen x {v}
  | split {T : Finset V} (P : Finpartition T) :
      TightQuotient x P →
      (∀ A ∈ P.parts, Chosen x A) →
      (∀ {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
        (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)),
        QuotientCuts x P u e → ¬ Obstruction u e) →
      Chosen x T

/-- A tight quotient has a minimum of two parts. -/
theorem TightQuotient.two_le_parts {T : Finset V} {P : Finpartition T}
    (hP : TightQuotient x P) : 2 ≤ P.parts.card := by
  by_contra! h
  have hcases : P.parts.card = 0 ∨ P.parts.card = 1 := by omega
  rcases hcases with h0 | h1
  · have hemp : P.parts = ∅ := card_eq_zero.mp h0
    have hT : T = ∅ := by
      rw [← P.biUnion_parts, hemp, biUnion_empty]
    have hcut := hP.1
    rw [hT] at hcut
    simp [cutWeight, crossWeight] at hcut
  · obtain ⟨A, hA⟩ := card_eq_one.mp h1
    have hsub := (hP.2.1 A (by simp [hA])).2
    have hT : T = A := by
      rw [← P.biUnion_parts, hA, singleton_biUnion]
      rfl
    exact hsub.ne hT.symm

/-- A binary tight split gives `Chosen` without an obstruction check. -/
theorem Chosen.binary {T : Finset V} (P : Finpartition T)
    (hT : cutWeight x T = 2) (h2 : P.parts.card = 2)
    (hcut : ∀ A ∈ P.parts, cutWeight x A = 2)
    (hchild : ∀ A ∈ P.parts, Chosen x A) :
    Chosen x T := by
  refine Chosen.split P ⟨hT, ?_, ?_⟩ hchild ?_
  · intro A hA
    refine ⟨hcut A hA, ?_⟩
    have hsub : A ⊆ T := part_sub P ⟨A, hA⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    have h1 : 1 < P.parts.card := by omega
    obtain ⟨B, hB, hBA⟩ := exists_ne_of_one_lt_card h1 A
    obtain ⟨y, hyB⟩ := P.nonempty_of_mem_parts hB
    have hyT : y ∈ T := part_sub P ⟨B, hB⟩ hyB
    have hyA : y ∈ A := heq ▸ hyT
    exact disjoint_left.mp (P.disjoint hB hA hBA) hyB hyA
  · intro Q hQ hQ2
    have hlt := card_lt_card hQ
    omega
  · intro B _ u e _ hobs
    have h3 := hobs.size
    rw [Fintype.card_coe, h2] at h3
    omega

/-- Global `QuotientRules` gives a `Chosen` decomposition for each tight set. -/
theorem chosen_of_quotientRules (hx : SubtourFeasible x) (hr : QuotientRules x)
    {T : Finset V} (hT : cutWeight x T = 2) :
    Chosen x T := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h k ih =>
    by_cases hk : k < 2
    · have hcases : T.card = 0 ∨ T.card = 1 := by omega
      rcases hcases with h0 | h1
      · rw [card_eq_zero.mp h0] at hT
        simp [cutWeight, crossWeight] at hT
      · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
        exact Chosen.single v
    · have h2 : 2 ≤ T.card := by omega
      obtain ⟨P, _, hA, hq⟩ :=
        proper_partition (fun A => cutWeight x A = 2) hx.degree_two h2
      have hP : TightQuotient x P := ⟨hT, hA, hq⟩
      refine Chosen.split P hP ?_ (hr P hP)
      intro A hAmem
      have hlt : A.card < k := hn ▸ card_lt_card (hA A hAmem).2
      exact ih A.card hlt (hA A hAmem).1 rfl

/-- A `Chosen` decomposition gives an ordered shore for `graphPoint 4`. -/
theorem Chosen.orderedShore {E : Type} [Fintype E] {g : E → V × V}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : SubtourFeasible (graphPoint 4 g))
    {T : Finset V} (h : Chosen (graphPoint 4 g) T) :
    OrderedShore g T := by
  induction h with
  | single v =>
    exact OrderedShore.one hl v ((graph_tight g {v}).mp (hx.degree_two v))
  | @split T P hP _ hrule ih =>
    have hT : (rim g T).card = 4 := (graph_tight g T).mp hP.1
    have hTne : T ≠ univ := by
      intro heq
      rw [heq] at hT
      have hemp : rim g (univ : Finset V) = ∅ := by
        ext e
        simp [mem_rim]
      rw [hemp] at hT
      simp at hT
    have hc : ∀ A : Finset V, A ⊆ T → A.Nonempty → 4 ≤ (rim g A).card := by
      intro A hsub hne
      have hAne : A ≠ univ := fun heq => hTne (subset_antisymm (subset_univ T) (heq ▸ hsub))
      have hsubtour := hx.subtour A hne hAne
      rw [graphPoint_cut, ← rim_card] at hsubtour
      norm_num at hsubtour
      exact_mod_cast (show (4 : ℝ) ≤ (rim g A).card by linarith)
    let r : Fin 4 ≃ ↥(rim g T) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hT])
    have hchild (i : P.parts) : OrderedShore g i := ih i.val i.property
    unfold OrderedShore at hchild
    choose d hd using hchild
    have hu := part_pins r d
    have hr := part_regular r P hc (fun A hA => (graph_tight g A).mp (hP.2.1 A hA).1)
    have hparts := hP.two_le_parts
    by_cases h2 : P.parts.card = 2
    · have hcard : Fintype.card P.parts = 2 := by rw [Fintype.card_coe]; exact h2
      obtain ⟨σ, hw⟩ := two_children hcard hu hr.loopless
      exact ordered_of_connector r d hd σ hw
    · have h3 : 3 ≤ Fintype.card P.parts := by rw [Fintype.card_coe]; omega
      have hq : ∀ Q : Finset (Finset V), Q ⊂ P.parts → 2 ≤ Q.card →
          (rim g (Q.biUnion id)).card ≠ 4 := fun Q hQ hQ2 hcard =>
        hP.2.2 Q hQ hQ2 ((graph_tight g _).mpr hcard)
      have ht := part_strict r P hr hq
      exact Classical.byContradiction fun hn =>
        hrule (parentEnd r d) (partLink d) (quotient_cuts_of_part g P r d)
          ⟨h3, hu, hr, ht, fun σ hw => hn (ordered_of_connector r d hd σ hw)⟩

private theorem subtourFeasible_nontrivial (hx : SubtourFeasible x) (v : V) :
    Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hcompl : ({v} : Finset V)ᶜ = ∅ := by
    ext w
    simp [Subsingleton.elim w v]
  have hd := hx.degree_two v
  simp [degree, cutWeight, crossWeight, hcompl] at hd

private theorem half_integral_graph (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) :
    ∃ (E : Type) (_ : Fintype E) (g : E → V × V),
      x = graphPoint 4 g ∧ ∀ e, (g e).1 ≠ (g e).2 := by
  have hscale (i j) : ∃ m : ℕ, ((4 : ℕ) : ℝ) * x i j = 2 * (m : ℝ) := by
    obtain ⟨m, hm⟩ := hh i j
    exact ⟨m, by push_cast; linarith⟩
  obtain ⟨E, _, g, hl, _, _, rfl⟩ := graph_representation hx 4 (by decide) hscale
  exact ⟨E, _, g, rfl, hl⟩

/-- One root with a `Chosen` complement gives the metric bound of `4 / 3`. -/
theorem chosen_root_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (o : V) (ho : Chosen x (univ.erase o))
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3) * objective c x := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx r
  obtain ⟨E, _, g, rfl, hl⟩ := half_integral_graph hx hh
  obtain ⟨l, htour, hm⟩ :=
    (ho.orderedShore hl hx).rooted_four_thirds g hl o r c hsym hz ht
  have hnonneg : ∀ i j, 0 ≤ c i j := fun i j => by
    linarith [ht i j i, hsym j i, hz i]
  have hsum : 0 ≤ ∑ e, if (g e).1 = o ∨ (g e).2 = o then c (g e).1 (g e).2 else 0 :=
    sum_nonneg fun e _ => by split_ifs <;> [exact hnonneg _ _; exact le_rfl]
  exact ⟨l, htour, hm.trans (by linarith)⟩

/-- A `Chosen` complement at each root gives the metric bound for each finite order. -/
theorem chosen_all_roots_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hall : ∀ o : V, Chosen x (univ.erase o))
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx r
  obtain ⟨E, _, g, rfl, hl⟩ := half_integral_graph hx hh
  obtain ⟨o, ho⟩ := exists_root_price g c hl hsym
  obtain ⟨l, htour, hm⟩ :=
    ((hall o).orderedShore hl hx).rooted_four_thirds g hl o r c hsym hz ht
  refine ⟨l, htour, hm.trans ?_⟩
  calc
    _ ≤ (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * (4 * objective c (graphPoint 4 g) / Fintype.card V) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left ho (by norm_num)) _
    _ = _ := by ring

#print axioms TightQuotient.two_le_parts
#print axioms Chosen.binary
#print axioms chosen_of_quotientRules
#print axioms Chosen.orderedShore
#print axioms chosen_root_ratio
#print axioms chosen_all_roots_ratio

end
end CutParityLaw
