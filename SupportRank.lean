import SlackColors
import LaminarCount
import Mathlib.LinearAlgebra.Dimension.Finite

namespace FractionalCuts

open Finset

private theorem mem_innerEdges_iff {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V} {i j : V} :
    (i, j) ∈ innerEdges x U ↔
      i ∈ U ∧ j ∈ U ∧ i < j ∧ 0 < x i j := by
  simp [innerEdges]

private theorem reverse_not_mem_innerEdges {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V} {i j : V}
    (h : (i, j) ∈ innerEdges x U) : (j, i) ∉ innerEdges x U := by
  intro hr
  exact lt_asymm (mem_innerEdges_iff.mp h).2.2.1
    (mem_innerEdges_iff.mp hr).2.2.1

private noncomputable def symExtend {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V}
    (w : ↑(innerEdges x U) → ℝ) (i j : V) : ℝ :=
  if h : (i, j) ∈ innerEdges x U then w ⟨(i, j), h⟩
  else if h : (j, i) ∈ innerEdges x U then w ⟨(j, i), h⟩ else 0

private theorem symExtend_symm {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V}
    (w : ↑(innerEdges x U) → ℝ) (i j : V) :
    symExtend w i j = symExtend w j i := by
  classical
  by_cases hij : (i, j) ∈ innerEdges x U
  · have hji := reverse_not_mem_innerEdges hij
    simp [symExtend, hij, hji]
  · by_cases hji : (j, i) ∈ innerEdges x U
    · simp [symExtend, hij, hji]
    · simp [symExtend, hij, hji]

private theorem symExtend_zero_left {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V}
    (w : ↑(innerEdges x U) → ℝ) {i j : V} (hi : i ∉ U) :
    symExtend w i j = 0 := by
  classical
  have hij : (i, j) ∉ innerEdges x U := fun h => hi (mem_innerEdges_iff.mp h).1
  have hji : (j, i) ∉ innerEdges x U := fun h => hi (mem_innerEdges_iff.mp h).2.1
  simp [symExtend, hij, hji]

private theorem symExtend_zero_right {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V}
    (w : ↑(innerEdges x U) → ℝ) {i j : V} (hj : j ∉ U) :
    symExtend w i j = 0 := by
  rw [symExtend_symm]
  exact symExtend_zero_left w hj

private theorem symExtend_add {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V}
    (w z : ↑(innerEdges x U) → ℝ) (i j : V) :
    symExtend (w + z) i j = symExtend w i j + symExtend z i j := by
  classical
  by_cases hij : (i, j) ∈ innerEdges x U <;>
    by_cases hji : (j, i) ∈ innerEdges x U <;>
    simp [symExtend, hij, hji]

private theorem symExtend_smul {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V} (c : ℝ)
    (w : ↑(innerEdges x U) → ℝ) (i j : V) :
    symExtend (c • w) i j = c * symExtend w i j := by
  classical
  by_cases hij : (i, j) ∈ innerEdges x U <;>
    by_cases hji : (j, i) ∈ innerEdges x U <;>
    simp [symExtend, hij, hji]

private theorem cutWeight_inter {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} {U : Finset V}
    (w : ↑(innerEdges x U) → ℝ) (S : Finset V) :
    cutWeight (symExtend w) S = cutWeight (symExtend w) (S ∩ U) := by
  classical
  unfold cutWeight crossWeight
  have outer (T : Finset V) :
      (∑ i ∈ S, ∑ j ∈ T, symExtend w i j) =
        ∑ i ∈ S ∩ U, ∑ j ∈ T, symExtend w i j := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hiS hi
    have hiU : i ∉ U := fun hiU => hi (Finset.mem_inter.mpr ⟨hiS, hiU⟩)
    apply Finset.sum_eq_zero
    intro j _
    exact symExtend_zero_left w hiU
  rw [outer Sᶜ]
  apply Finset.sum_congr rfl
  intro i hi
  have restrict (T : Finset V) :
      (∑ j ∈ T, symExtend w i j) = ∑ j ∈ T ∩ U, symExtend w i j := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hjT hj
    have hjU : j ∉ U := fun hjU => hj (Finset.mem_inter.mpr ⟨hjT, hjU⟩)
    exact symExtend_zero_right w hjU
  rw [restrict Sᶜ, restrict (S ∩ U)ᶜ]
  congr 1
  ext j
  by_cases hjS : j ∈ S <;> by_cases hjU : j ∈ U <;> simp [hjS, hjU]

private theorem restricted_laminar {V : Type*} [Fintype V] [LinearOrder V]
    (L : Finset (Finset V))
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (U : Finset V) :
    let R := (L.image fun S => S ∩ U).erase ∅
    (∀ A ∈ R, A.Nonempty ∧ A ⊆ U) ∧
      (∀ A ∈ R, ∀ B ∈ R, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      R.card ≤ L.card := by
  classical
  dsimp
  constructor
  · intro A hA
    have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    obtain ⟨S, hSL, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hA)
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hne,
      fun _ h => (Finset.mem_inter.mp h).2⟩
  constructor
  · intro A hA B hB
    obtain ⟨S, hSL, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hA)
    obtain ⟨T, hTL, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    rcases hl S hSL T hTL with h | h | h
    · left
      exact Finset.disjoint_left.mpr fun z hzS hzT =>
        Finset.disjoint_left.mp h (Finset.mem_inter.mp hzS).1
          (Finset.mem_inter.mp hzT).1
    · exact Or.inr (Or.inl fun _ hz => Finset.mem_inter.mpr
        ⟨h (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩)
    · exact Or.inr (Or.inr fun _ hz => Finset.mem_inter.mpr
        ⟨h (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩)
  · exact le_trans Finset.card_erase_le Finset.card_image_le

/-- Only proper nonempty traces give equations on the internal edges. -/
theorem innerEdges_card_le_traces {V : Type} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (L : Finset (Finset V))
    (hker : ∀ y : V → V → ℝ,
      (∀ u v, y u v = y v u) →
      (∀ u v, x u v = 0 → y u v = 0) →
      (∀ S ∈ L, cutWeight y S = 0) → y = 0) :
    ∀ U : Finset V, (innerEdges x U).card ≤
      (((L.image fun S => S ∩ U).erase ∅).erase U).card := by
  classical
  intro U
  let R := ((L.image fun S => S ∩ U).erase ∅).erase U
  let Phi : (↑(innerEdges x U) → ℝ) →ₗ[ℝ] (↑R → ℝ) :=
    { toFun := fun w T => cutWeight (symExtend w) T.1
      map_add' := by
        intro w z
        funext T
        simp [cutWeight, crossWeight, symExtend_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c w
        funext T
        simp [cutWeight, crossWeight, symExtend_smul, Finset.mul_sum] }
  have hPhi : Function.Injective Phi := by
    intro w z hwz
    let y : V → V → ℝ := symExtend (w - z)
    have hysymm : ∀ i j, y i j = y j i := by
      intro i j
      exact symExtend_symm (w - z) i j
    have hysupport : ∀ i j, x i j = 0 → y i j = 0 := by
      intro i j hxij
      have hij : (i, j) ∉ innerEdges x U := fun h =>
        (mem_innerEdges_iff.mp h).2.2.2.ne' hxij
      have hji : (j, i) ∉ innerEdges x U := fun h =>
        (mem_innerEdges_iff.mp h).2.2.2.ne' (by simpa [hx.symm i j] using hxij)
      simp [y, symExtend, hij, hji]
    have hycuts : ∀ S ∈ L, cutWeight y S = 0 := by
      intro S hSL
      rw [show cutWeight y S = cutWeight y (S ∩ U) by
        exact cutWeight_inter (w - z) S]
      by_cases hne : S ∩ U = ∅
      · simp [hne, cutWeight, crossWeight]
      · by_cases hall : S ∩ U = U
        · rw [hall]
          exact sum_eq_zero fun i _ => sum_eq_zero fun j hj =>
            symExtend_zero_right (w - z) (mem_compl.mp hj)
        have hmem : S ∩ U ∈ R := mem_erase.mpr
          ⟨hall, mem_erase.mpr ⟨hne, mem_image.mpr ⟨S, hSL, rfl⟩⟩⟩
        have hd : Phi (w - z) = 0 := by
          rw [map_sub, hwz, sub_self]
        exact congrFun hd ⟨S ∩ U, hmem⟩
    have hyzero := hker y hysymm hysupport hycuts
    funext e
    have he := congrFun (congrFun hyzero e.1.1) e.1.2
    have hrev := reverse_not_mem_innerEdges e.2
    apply sub_eq_zero.mp
    simpa [y, symExtend, e.2, hrev] using he
  have hrank := LinearMap.finrank_le_finrank_of_injective hPhi
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hrank
  exact hrank

theorem innerEdges_card_lt_twice {V : Type} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (L : Finset (Finset V))
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hker : ∀ y : V → V → ℝ,
      (∀ u v, y u v = y v u) →
      (∀ u v, x u v = 0 → y u v = 0) →
      (∀ S ∈ L, cutWeight y S = 0) → y = 0) :
    ∀ U : Finset V, U.Nonempty → (innerEdges x U).card < 2 * U.card := by
  classical
  intro U hU
  let R : Finset (Finset V) := (L.image fun S => S ∩ U).erase ∅
  have hR :
      (∀ A ∈ R, A.Nonempty ∧ A ⊆ U) ∧
        (∀ A ∈ R, ∀ B ∈ R, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
        R.card ≤ L.card := by
    simpa [R] using restricted_laminar L hl U
  have hRcard : R.card < 2 * U.card :=
    laminar_count U hU R hR.1 hR.2.1
  exact lt_of_le_of_lt ((innerEdges_card_le_traces hx L hker U).trans card_erase_le) hRcard

#print axioms innerEdges_card_le_traces

#print axioms innerEdges_card_lt_twice

end FractionalCuts
