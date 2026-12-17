import TripleWeights

namespace FractionalCuts

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem repeated_zero
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0) {v a b : V}
    (h : v = a ∨ v = b ∨ a = b) : U v a b = 0 := by
  rcases h with rfl | rfl | rfl
  · rw [harms, hcenters, hdiag]
  · rw [hcenters, hdiag]
  · exact hdiag _ _

omit [Fintype V] in
theorem tripleMass_insert
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0)
    (S : Finset V) {v : V} (hv : v ∉ S) :
    tripleMass U (insert v S) = tripleMass U S +
      3 * ∑ a ∈ S, ∑ b ∈ S, U v a b := by
  unfold tripleMass
  simp only [sum_insert hv]
  have h0 (a : V) : U v v a = 0 :=
    repeated_zero harms hcenters hdiag (Or.inl rfl)
  have h1 (a : V) : U v a v = 0 :=
    repeated_zero harms hcenters hdiag (Or.inr (Or.inl rfl))
  have h2 (a : V) : U a v v = 0 :=
    repeated_zero harms hcenters hdiag (Or.inr (Or.inr rfl))
  simp only [h0, h1, h2, zero_add, sum_const_zero]
  have hc : (∑ a ∈ S, ∑ b ∈ S, U a v b) =
      ∑ a ∈ S, ∑ b ∈ S, U v a b := by
    apply sum_congr rfl
    intro a ha
    exact sum_congr rfl fun b _ => hcenters a v b
  have ha : (∑ a ∈ S, ∑ b ∈ S, U a b v) =
      ∑ a ∈ S, ∑ b ∈ S, U v a b := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [harms a b v, hcenters a v b]
  simp only [sum_add_distrib]
  rw [hc, ha]
  ring

omit [Fintype V] in
theorem tripleMass_erase
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    tripleMass U S = tripleMass U (S.erase v) +
      3 * ∑ a ∈ S, ∑ b ∈ S, U v a b := by
  have hrow : (∑ a ∈ S, ∑ b ∈ S, U v a b) =
      ∑ a ∈ S.erase v, ∑ b ∈ S.erase v, U v a b := by
    conv_lhs => rw [← insert_erase hv]
    simp only [sum_insert (not_mem_erase v S)]
    have h0 (a : V) : U v v a = 0 :=
      repeated_zero harms hcenters hdiag (Or.inl rfl)
    have h1 (a : V) : U v a v = 0 :=
      repeated_zero harms hcenters hdiag (Or.inr (Or.inl rfl))
    simp [h0, h1]
  have hexpand := tripleMass_insert harms hcenters hdiag (S.erase v) (not_mem_erase v S)
  rw [insert_erase hv] at hexpand
  rw [hexpand, hrow]

omit [Fintype V] in
theorem three_row_le_tripleMass
    (hnonneg : ∀ v a b, 0 ≤ U v a b)
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    3 * (∑ a ∈ S, ∑ b ∈ S, U v a b) ≤ tripleMass U S := by
  rw [tripleMass_erase harms hcenters hdiag S hv]
  have hmass : 0 ≤ tripleMass U (S.erase v) := by
    unfold tripleMass
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => hnonneg a b c
  linarith

theorem defect_erase_eq_zero
    (harms : ∀ v a b, U v a b = U v b a)
    (hcenters : ∀ v a b, U v a b = U a v b)
    (hdiag : ∀ v a, U v a a = 0)
    (hdegree : ∀ v, ∑ a, used U v a = 2) (v : V) :
    defect U (univ.erase v) = 0 := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have htotal : tripleMass U univ = 2 * (Fintype.card V : ℝ) := by
    unfold tripleMass
    calc
      (∑ w ∈ univ, ∑ a ∈ univ, ∑ b ∈ univ, U w a b) =
          ∑ _w : V, (2 : ℝ) := by
        apply sum_congr rfl
        intro w hw
        simpa [used] using hdegree w
      _ = 2 * (Fintype.card V : ℝ) := by simp [mul_comm]
  have hrow : (∑ a ∈ (univ : Finset V), ∑ b ∈ univ, U v a b) = 2 := by
    simpa [used] using hdegree v
  have hsplit := tripleMass_erase harms hcenters hdiag (univ : Finset V) (mem_univ v)
  have herase : tripleMass U (univ.erase v) = 2 * (Fintype.card V : ℝ) - 6 := by
    rw [htotal, hrow] at hsplit
    linarith
  unfold defect
  rw [herase, card_erase_of_mem (mem_univ v), card_univ,
    Nat.cast_sub hcard]
  ring

#print axioms tripleMass_insert
#print axioms tripleMass_erase
#print axioms three_row_le_tripleMass
#print axioms defect_erase_eq_zero

end
end FractionalCuts
