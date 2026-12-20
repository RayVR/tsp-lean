import SpareCover

/-!
# Spare copies for an even edge set

Add a second copy of each edge outside `X`.
If `X` is even, the new graph is even.
For each shore, the new cut size plus the cut size in `X` equals twice the initial cut size.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem sum_spare {M : Type} [AddCommMonoid M] (φ : V × V → M) :
    (∑ e, φ (Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val) e)) +
      ∑ e ∈ X, φ (g e) = (∑ e, φ (g e)) + ∑ e, φ (g e) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_coe_sort (Xᶜ : Finset E) (fun e => φ (g e)),
    add_assoc, add_comm (∑ e ∈ Xᶜ, φ (g e)), sum_add_sum_compl]

omit [Fintype V] in
theorem spare_copies (heven : EvenState g X) :
    let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
    EvenState h univ ∧ (∀ U : Finset V, (border h U).card +
      (X ∩ border g U).card = 2 * (border g U).card) := by
  intro h
  refine ⟨fun f => ?_, fun U => ?_⟩
  · have hsum := sum_spare (g := g) (X := X) (fun p => f p.1 + f p.2)
    rw [heven f, add_zero, CharTwo.add_self_eq_zero] at hsum
    exact hsum
  · let ind : V × V → ℕ := fun p => if ¬ (p.1 ∈ U ↔ p.2 ∈ U) then 1 else 0
    have hcard : ∀ {F : Type} [Fintype F] (k : F → V × V),
        (border k U).card = ∑ e, ind (k e) := fun k => by
      simp [border, ind, card_filter]
    have hinter : (X ∩ border g U).card = ∑ e ∈ X, ind (g e) := by
      have heq : X ∩ border g U = X.filter fun e => ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) := by
        ext e
        simp [mem_border]
      rw [heq, card_filter]
    rw [hcard h, hinter, hcard g, two_mul]
    exact sum_spare (g := g) (X := X) ind

#print axioms sum_spare
#print axioms spare_copies

end
end RailBridge.Uniform

/-!
# Three tours from one connected even edge set

In two copies of a graph, reserve one copy of the first walk.
Only a cut of size four that lies in the first walk can have fewer than six edges left.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

/-- Add a first walk to two tours that use the residual budget. -/
theorem complete_first_walk [Nontrivial V] (r : V) (hc : Connected g X) (he : EvenState g X)
    (hpair : let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
      ∃ L : Bool → List V, (∀ i, IsTour r (L i)) ∧
        ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          (∑ i, pathCost c r (L i) r) ≤ ∑ e, c (h e).1 (h e).2) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨l, hl, pl⟩ := even_connected_tour r he hc
  obtain ⟨k, hk, pk⟩ := hpair
  refine ⟨![l, k true, k false], ?_, fun c hs hz ht' => ?_⟩
  · intro i
    fin_cases i <;> simp [hl, hk]
  · have hpair := pk c hs hz ht'
    rw [Fintype.sum_bool] at hpair
    have htotal := sum_spare (g := g) (X := X) (fun p => c p.1 p.2)
    rw [Fin.sum_univ_three]
    dsimp
    linarith [pl c hs hz ht']

#print axioms complete_first_walk

/-- The first walk can use all four cut edges if three vertices meet all such shores. -/
theorem charged_first_walk [Nontrivial V] (r : V)
    (hc : Connected g X) (he : EvenState g X)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ (border g U).card)
    (T : Finset V) (ht : T.card ≤ 3)
    (hit : ∀ U : Finset V, (border g U).card = 4 → border g U ⊆ X →
      ∃ v ∈ U, v ∈ T) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 2 * ∑ e, c (g e).1 (g e).2 := by
  let h := Sum.elim g (fun e : ↥(Xᶜ : Finset E) => g e.val)
  obtain ⟨hpar, hcard⟩ := spare_copies he
  have hle (U : Finset V) : (border g U).card ≤ (border h U).card := by
    have hh := hcard U
    have hm : (X ∩ border g U).card ≤ (border g U).card := card_le_card inter_subset_right
    change (border h U).card + _ = _ at hh
    omega
  have hh (U : Finset V) (hu : (border h U).card = 4) : ∃ v ∈ U, v ∈ T := by
    have hn : U.Nonempty := by
      by_contra h0
      simp [not_nonempty_iff_eq_empty.mp h0, border] at hu
    have hp : U ≠ univ := by
      rintro rfl
      simp [border] at hu
    have h4 := (hcut U hn hp).antisymm ((hle U).trans hu.le)
    have hcount : (border h U).card + (X ∩ border g U).card = 2 * (border g U).card :=
      hcard U
    exact hit U h4.symm (inter_eq_right.mp
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  exact complete_first_walk r hc he (two_spare_tours r hpar
    (fun U hn hp => (hcut U hn hp).trans (hle U)) T ht hh)

#print axioms charged_first_walk

end
end RailBridge.Uniform
