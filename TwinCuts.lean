import CutObjectives

/-!
# Cut weight bound for twin rows

A symmetric matrix has zero diagonal, row sum `2`, and values of `2 / 3` or less.
Each twin-closed cut with two or more vertices on each side has weight `8 / 3` or more.
Then all cuts with two or more vertices on each side have weight `8 / 3` or more.
-/

namespace FractionalCuts

open Finset

private lemma cutWeight_card_two {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hs : ∀ a b, x a b = x b a) (hd : ∀ a, x a a = 0)
    (hr : ∀ a, ∑ b, x a b = 2) (he : ∀ a b, x a b ≤ 2 / 3)
    {A : Finset V} (hA : A.card = 2) : 8 / 3 ≤ cutWeight x A := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
  have hsum : ∀ u : V, ∑ v ∈ ({a, b} : Finset V)ᶜ, x u v = 2 - (x u a + x u b) := by
    intro u
    have h1 := Finset.sum_add_sum_compl ({a, b} : Finset V) (fun v => x u v)
    rw [hr u, Finset.sum_pair hab] at h1
    linarith
  have hcut : cutWeight x {a, b} = 4 - 2 * x a b := by
    unfold cutWeight crossWeight
    rw [Finset.sum_pair hab, hsum a, hsum b, hd a, hd b, hs b a]
    ring
  linarith [he a b]

/-- Deletion of one vertex adds its internal weight and removes its external weight. -/
lemma cutWeight_erase {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hs : ∀ a b, x a b = x b a) (hd : ∀ a, x a a = 0)
    {T : Finset V} {u : V} (hu : u ∈ T) :
    cutWeight x (T.erase u) = cutWeight x T + ∑ w ∈ T, x u w - ∑ w ∈ Tᶜ, x u w := by
  have hc : (T.erase u)ᶜ = insert u Tᶜ := by
    ext w
    by_cases hwu : w = u <;> simp [hwu, hu]
  have h1 : cutWeight x T = crossWeight x (T.erase u) Tᶜ + ∑ w ∈ Tᶜ, x u w := by
    unfold cutWeight crossWeight
    rw [← Finset.add_sum_erase T (fun a => ∑ b ∈ Tᶜ, x a b) hu, add_comm]
  have h2 : cutWeight x (T.erase u) = crossWeight x (T.erase u) Tᶜ + ∑ w ∈ T.erase u, x w u := by
    unfold cutWeight crossWeight
    rw [hc]
    have hu' : u ∉ Tᶜ := by simp [hu]
    simp_rw [Finset.sum_insert hu', Finset.sum_add_distrib, add_comm]
  have h3 : ∑ w ∈ T.erase u, x w u = ∑ w ∈ T, x u w := by
    calc
      ∑ w ∈ T.erase u, x w u = ∑ w ∈ T.erase u, x u w :=
        Finset.sum_congr rfl fun w _ => hs w u
      _ = ∑ w ∈ T, x u w := by
        rw [← Finset.add_sum_erase T (fun w => x u w) hu, hd u, zero_add]
  linarith

/-- Each cut with two or more vertices on each side has weight `8 / 3` or more. -/
theorem twin_cuts {V I : Type} [Fintype V] [DecidableEq V] (f : V → I)
    {x : V → V → ℝ} (hs : ∀ a b, x a b = x b a) (hd : ∀ a, x a a = 0)
    (hr : ∀ a, ∑ b, x a b = 2) (he : ∀ a b, x a b ≤ 2/3)
    (ht : ∀ a b, f a = f b → ∀ v, x a v = x b v)
    (hc : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      (∀ u v, f u = f v → u ∈ S → v ∈ S) → 8/3 ≤ cutWeight x S)
    (S : Finset V) (hS : 2 ≤ S.card) (hp : 2 ≤ Sᶜ.card) : 8/3 ≤ cutWeight x S := by
  classical
  let C : Finset (Finset V) := univ.filter fun T => 2 ≤ T.card ∧ 2 ≤ Tᶜ.card
  have hSC : S ∈ C := mem_filter.mpr ⟨mem_univ S, hS, hp⟩
  obtain ⟨T₀, hT₀C, hT₀min⟩ := exists_min_image C (cutWeight x) ⟨S, hSC⟩
  let M : Finset (Finset V) := C.filter fun T => cutWeight x T = cutWeight x T₀
  have hT₀M : T₀ ∈ M := mem_filter.mpr ⟨hT₀C, rfl⟩
  obtain ⟨T, hTM, hTcard⟩ := exists_min_image M Finset.card ⟨T₀, hT₀M⟩
  obtain ⟨hTC, hTeq⟩ := mem_filter.mp hTM
  obtain ⟨hT2, hTc2⟩ := (mem_filter.mp hTC).2
  have hTmin : ∀ W ∈ C, cutWeight x T ≤ cutWeight x W := fun W hW =>
    hTeq.symm ▸ hT₀min W hW
  suffices hT : 8 / 3 ≤ cutWeight x T from hT.trans (hTmin S hSC)
  by_cases h2 : T.card = 2
  · exact cutWeight_card_two hs hd hr he h2
  by_cases hc2 : Tᶜ.card = 2
  · rw [← cutWeight_compl hs T]
    exact cutWeight_card_two hs hd hr he hc2
  by_cases hcl : ∀ u v, f u = f v → u ∈ T → v ∈ T
  · exact hc T hT2 hTc2 hcl
  push_neg at hcl
  obtain ⟨u, v, hf, hu, hv⟩ := hcl
  have hT1C : T.erase u ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [card_erase_of_mem hu]
      omega
    · exact hTc2.trans (card_le_card (compl_subset_compl.mpr (erase_subset u T)))
  have hins : (insert v T)ᶜ = Tᶜ.erase v := by
    ext w
    by_cases hwv : w = v <;> simp [hwv]
  have hT2C : insert v T ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact hT2.trans (card_le_card (subset_insert v T))
    · rw [hins, card_erase_of_mem (mem_compl.mpr hv)]
      omega
  have hsplit : cutWeight x (T.erase u) + cutWeight x (insert v T) = 2 * cutWeight x T := by
    have he1 := cutWeight_erase hs hd hu
    have he2 : cutWeight x (insert v T) =
        cutWeight x T + ∑ w ∈ Tᶜ, x v w - ∑ w ∈ T, x v w := by
      rw [← cutWeight_compl hs (insert v T), hins,
        cutWeight_erase hs hd (mem_compl.mpr hv), cutWeight_compl hs T, compl_compl]
    have hrow := ht u v hf
    simp_rw [hrow] at he1
    linarith
  have hT1eq : cutWeight x (T.erase u) = cutWeight x T :=
    le_antisymm (by linarith [hTmin (insert v T) hT2C]) (hTmin (T.erase u) hT1C)
  have hT1M : T.erase u ∈ M := mem_filter.mpr ⟨hT1C, hT1eq.trans hTeq⟩
  have hle : T.card ≤ (T.erase u).card := hTcard (T.erase u) hT1M
  rw [card_erase_of_mem hu] at hle
  omega

#print axioms twin_cuts

end FractionalCuts
