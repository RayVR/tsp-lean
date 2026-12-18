import CycleSquare
import TourCertificate
import Mathlib.GroupTheory.Perm.Option

/-!
This module inserts one new city into an edge of a Hamilton cycle.
-/

namespace FractionalCuts

open Equiv Finset Function Set

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Insert `none` before the vertex `v`. -/
def directSubdivision (P : Equiv.Perm V) (v : V) : Equiv.Perm (Option V) :=
  Equiv.swap none (some v) * Equiv.optionCongr P

omit [Fintype V] in
private theorem directSubdivision_none (P : Equiv.Perm V) (v : V) :
    directSubdivision P v none = some v := by
  simp [directSubdivision, Equiv.Perm.mul_apply]

omit [Fintype V] in
private theorem directSubdivision_tail (P : Equiv.Perm V) {u v : V} (huv : P u = v) :
    directSubdivision P v (some u) = none := by
  simp [directSubdivision, Equiv.Perm.mul_apply, huv]

omit [Fintype V] in
private theorem directSubdivision_other (P : Equiv.Perm V) {u v x : V}
    (huv : P u = v) (hxu : x ≠ u) :
    directSubdivision P v (some x) = some (P x) := by
  have hxv : P x ≠ v := by
    rw [← huv]
    exact P.injective.ne hxu
  simp only [directSubdivision, Equiv.Perm.mul_apply, Equiv.optionCongr_apply,
    Option.map_some']
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]

omit [Fintype V] [DecidableEq V] in
private theorem optionCongr_pow_some (P : Equiv.Perm V) (x : V) :
    ∀ n : ℕ, (Equiv.optionCongr P ^ n) (some x) = some ((P ^ n) x)
  | 0 => rfl
  | n + 1 => by
      rw [pow_succ', Equiv.Perm.mul_apply, optionCongr_pow_some P x n,
        pow_succ', Equiv.Perm.mul_apply]
      rfl

omit [DecidableEq V] in
private theorem optionCongr_sameCycle_some (P : Equiv.Perm V) {u x : V}
    (h : P.SameCycle u x) :
    Equiv.Perm.SameCycle (Equiv.optionCongr P) (some u) (some x) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  refine ⟨(n : ℕ), ?_⟩
  rw [zpow_natCast, optionCongr_pow_some, hn]

omit [Fintype V] in
private theorem directSubdivision_old_edges (P : Equiv.Perm V) {u v : V}
    (huv : P u = v) (huvne : u ≠ v) (i j : V) :
    permEdge (directSubdivision P v) (some i) (some j) +
        TourCertificate.edgeUse i j u v = permEdge P i j := by
  by_cases hi : i = u <;> by_cases hj : j = u
  · subst i
    subst j
    have hpu : P u ≠ u := by rw [huv]; exact huvne.symm
    simp [permEdge, TourCertificate.edgeUse, directSubdivision_tail P huv, huvne,
      huvne.symm, hpu]
  · subst i
    simp only [permEdge]
    rw [directSubdivision_tail P huv, directSubdivision_other P huv hj]
    have hpju : P j ≠ v := by
      rw [← huv]
      exact P.injective.ne hj
    simp [TourCertificate.edgeUse, huv, hj, huvne, hpju, eq_comm]
    omega
  · subst j
    simp only [permEdge]
    rw [directSubdivision_other P huv hi, directSubdivision_tail P huv]
    have hpiu : P i ≠ v := by
      rw [← huv]
      exact P.injective.ne hi
    simp [TourCertificate.edgeUse, huv, hi, huvne, hpiu, eq_comm]
  · simp only [permEdge]
    rw [directSubdivision_other P huv hi, directSubdivision_other P huv hj]
    have hpi : P i = v ↔ i = u := by
      constructor
      · intro h
        apply P.injective
        rw [h, huv]
      · rintro rfl
        exact huv
    have hpj : P j = v ↔ j = u := by
      constructor
      · intro h
        apply P.injective
        rw [h, huv]
      · rintro rfl
        exact huv
    simp [TourCertificate.edgeUse, hi, hj, Ne.symm hi, Ne.symm hj, hpi, hpj]

omit [Fintype V] in
private theorem directSubdivision_new_edges (P : Equiv.Perm V) {u v : V}
    (huv : P u = v) (i : V) :
    permEdge (directSubdivision P v) none (some i) =
      (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  by_cases hi : i = u
  · subst i
    simp only [permEdge]
    rw [directSubdivision_none, directSubdivision_tail P huv]
    by_cases huv' : u = v
    · subst v
      simp only [Option.some.injEq, if_true]
      rw [if_pos huv'.symm, if_pos huv']
    · simp [huv', Ne.symm huv']
  · simp only [permEdge]
    rw [directSubdivision_none, directSubdivision_other P huv hi]
    have hpiv : P i ≠ v := by
      rw [← huv]
      exact P.injective.ne hi
    simp [permEdge, hi, hpiv, eq_comm]

private theorem directSubdivision_isCycleOn (P : Equiv.Perm V) {u v : V}
    (hn : 3 ≤ Fintype.card V) (hP : P.IsCycleOn Set.univ) (huv : P u = v) :
    (directSubdivision P v).IsCycleOn Set.univ := by
  let Q : Equiv.Perm (Option V) := Equiv.optionCongr P
  have hnontrivial : (Set.univ : Set V).Nontrivial := by
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact Set.nontrivial_univ
  have hpfix : P u ≠ u := hP.apply_ne hnontrivial (Set.mem_univ u)
  have hsep : ¬ Q.SameCycle (some u) none := by
    intro h
    have hQnone : Q none = none := by rfl
    have hQsome : Q (some u) = some u := h.apply_eq_self_iff.mpr hQnone
    apply hpfix
    simpa [Q, Equiv.optionCongr_apply] using hQsome
  have hcover : ∀ x, Q.SameCycle (some u) x ∨ Q.SameCycle none x := by
    intro x
    cases x with
    | none => exact Or.inr Equiv.Perm.SameCycle.rfl
    | some x =>
        exact Or.inl (optionCongr_sameCycle_some P (hP.2 (Set.mem_univ u) (Set.mem_univ x)))
  have hcycle := merge_two_cycles Q hsep hcover
  have heq : directSubdivision P v = Q * Equiv.swap (some u) none := by
    calc
      directSubdivision P v = Equiv.swap (some v) none * Q := by
        simp only [directSubdivision, Q, Equiv.swap_comm]
      _ = Q * Equiv.swap (some u) none := by
        rw [mul_swap_eq_swap_mul]
        simp [Q, Equiv.optionCongr_apply, huv]
  rwa [heq]

/-- Insert `none` into the selected undirected edge. -/
def subdivideArc (P : Equiv.Perm V) (a b : V) : Equiv.Perm (Option V) :=
  if P a = b then directSubdivision P b else directSubdivision P a

omit [Fintype V] in
private theorem selected_orientation {P : Equiv.Perm V} {a b : V}
    (hedge : permEdge P a b = 1) :
    (P a = b ∧ a ≠ b) ∨ (P a ≠ b ∧ P b = a ∧ b ≠ a) := by
  have hne : a ≠ b := by
    intro h
    subst b
    by_cases hp : P a = a <;> simp [permEdge, hp] at hedge
  by_cases hab : P a = b
  · left
    exact ⟨hab, hne⟩
  · right
    have hba : P b = a := by
      simp only [permEdge, hab, if_false, zero_add] at hedge
      split at hedge
      · assumption
      · omega
    exact ⟨hab, hba, hne.symm⟩

/-- Subdivision preserves the Hamilton cycle. -/
theorem subdivideArc_isCycleOn {P : Equiv.Perm V} {a b : V}
    (hn : 3 ≤ Fintype.card V) (hP : P.IsCycleOn Set.univ)
    (hedge : permEdge P a b = 1) :
    (subdivideArc P a b).IsCycleOn Set.univ := by
  rcases selected_orientation hedge with hab | hba
  · rw [subdivideArc, if_pos hab.1]
    exact directSubdivision_isCycleOn P hn hP hab.1
  · rw [subdivideArc, if_neg hba.1]
    exact directSubdivision_isCycleOn P hn hP hba.2.1

omit [Fintype V] in
/-- Subdivision removes only the selected edge. -/
theorem subdivideArc_old_edges {P : Equiv.Perm V} {a b : V}
    (hedge : permEdge P a b = 1) (i j : V) :
    permEdge (subdivideArc P a b) (some i) (some j) +
        TourCertificate.edgeUse i j a b = permEdge P i j := by
  rcases selected_orientation hedge with hab | hba
  · rw [subdivideArc, if_pos hab.1]
    exact directSubdivision_old_edges P hab.1 hab.2 i j
  · rw [subdivideArc, if_neg hba.1, edgeUse_right_comm i j a b]
    exact directSubdivision_old_edges P hba.2.1 hba.2.2 i j

omit [Fintype V] in
/-- The new city has the two endpoints as its neighbors. -/
theorem subdivideArc_new_edges {P : Equiv.Perm V} {a b : V}
    (hedge : permEdge P a b = 1) (i : V) :
    permEdge (subdivideArc P a b) none (some i) =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  rcases selected_orientation hedge with hab | hba
  · rw [subdivideArc, if_pos hab.1]
    exact directSubdivision_new_edges P hab.1 i
  · rw [subdivideArc, if_neg hba.1]
    have h := directSubdivision_new_edges P hba.2.1 i
    omega

/-- One permutation supplies the cycle and the two exact edge identities. -/
theorem exists_subdivided_arc {P : Equiv.Perm V} {a b : V}
    (hn : 3 ≤ Fintype.card V) (hP : P.IsCycleOn Set.univ)
    (hedge : permEdge P a b = 1) :
    ∃ P' : Equiv.Perm (Option V),
      P'.IsCycleOn Set.univ ∧
      (∀ i j, permEdge P' (some i) (some j) +
        TourCertificate.edgeUse i j a b = permEdge P i j) ∧
      ∀ i, permEdge P' none (some i) =
        (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  exact ⟨subdivideArc P a b, subdivideArc_isCycleOn hn hP hedge,
    subdivideArc_old_edges hedge, subdivideArc_new_edges hedge⟩

#print axioms exists_subdivided_arc

end FractionalCuts
