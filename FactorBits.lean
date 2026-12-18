import RailForest

/-!
# Complementary factors on the contracted labels

An arc of the cap permutation joins two ports. A set of such arcs
gives a factor of degree two on the labels if each label has two
selected incidences. At a single rail, each end has one incidence.
At a double rail, the two incidences have the same end.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The single rails must have odd degree at each port. -/
private theorem through_boundary (C : Equiv.Perm (I × Bool)) (D : Finset I)
    (hd : ∀ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) →
      ∑ j, f j = ∑ i ∈ D, (f (i, false) + f (i, true))) :
    ∃ P : Finset (I × Bool), ∀ f : I × Bool → ZMod 2,
      (∑ j ∈ P, (f j + f (C j))) =
        ∑ i ∈ Dᶜ, (f (i, false) + f (i, true)) := by
  let T := univ.filter (fun j : I × Bool => j.1 ∉ D)
  have hsum (f : I × Bool → ZMod 2) :
      ∑ j ∈ T, f j = ∑ i ∈ Dᶜ, (f (i, false) + f (i, true)) := by
    simp only [T, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      compl_eq_univ_sdiff, sdiff_eq_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ D <;> simp [hi, add_comm]
  have heven (a : I × Bool) : Even (((univ.filter fun b => C.SameCycle a b) ∩ T).card) := by
    let O := univ.filter fun b => C.SameCycle a b
    let f : I × Bool → ZMod 2 := fun j => if j ∈ O then 1 else 0
    have hfix (j : I × Bool) : f j = f (C j) := by
      have h : C.SameCycle a j ↔ C.SameCycle a (C j) :=
        ⟨Equiv.Perm.SameCycle.apply_right, Equiv.Perm.SameCycle.of_apply_right⟩
      simp only [f, O, mem_filter, mem_univ, true_and, ← h]
    have hc := hd f hfix
    have hp := sum_add_sum_compl D (fun i => f (i, false) + f (i, true))
    have hf : ∑ i, (f (i, false) + f (i, true)) = ∑ j, f j := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]
    rw [hf, hc] at hp
    have hz : ∑ j ∈ T, f j = 0 := by
      rw [hsum]
      exact add_left_cancel (hp.trans (add_zero _).symm)
    have hm : (∑ j ∈ T, f j) = ((O ∩ T).card : ZMod 2) := by
      simp only [f, ← sum_filter, filter_mem_eq_inter, inter_comm T O, sum_const,
        nsmul_eq_mul, mul_one]
    exact ZMod.eq_zero_iff_even.mp (hm.symm.trans hz)
  obtain ⟨P, hp⟩ := perm_boundary C T heven
  exact ⟨P, fun f => (hp f).1.trans (hsum f)⟩

/-- A test of the boundary at one port gives the local parity equation. -/
private theorem through_bits (C : Equiv.Perm (I × Bool)) (D : Finset I)
    (P : Finset (I × Bool))
    (hp : ∀ f : I × Bool → ZMod 2,
      (∑ j ∈ P, (f j + f (C j))) = ∑ i ∈ Dᶜ, (f (i, false) + f (i, true)))
    (j : I × Bool) :
    (if j ∈ P then 1 else 0) + (if C.symm j ∈ P then 1 else 0) =
      (if j.1 ∈ D then 0 else 1 : ZMod 2) := by
  have h := hp (fun a => if a = j then 1 else 0)
  have heq (a : I × Bool) : C a = j ↔ a = C.symm j := C.apply_eq_iff_eq_symm_apply
  simp only [sum_add_distrib, heq] at h
  obtain ⟨i, b⟩ := j
  cases b <;> by_cases hi : i ∈ D <;> simpa [hi] using h

private theorem choose_bits (C : Equiv.Perm (I × Bool)) (B : Finset I)
    (hb : ∀ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) →
      ∑ j, f j = ∑ i ∈ B, (f (i, false) + f (i, true))) :
    ∃ D ⊆ B, ∃ a : I × Bool → ZMod 2,
      (∀ j, a j + a (C.symm j) = if j.1 ∈ D then 0 else 1) ∧
      ∀ i ∈ D, a (i, false) + a (i, true) = 1 := by
  obtain ⟨D, hsub, hd, hfree⟩ := independent_rails C B hb
  obtain ⟨P, hp⟩ := through_boundary C D hd
  let p := fun j => if j ∈ P then (1 : ZMod 2) else 0
  obtain ⟨f, hf, hchange⟩ := hfree (fun i => 1 - (p (i, false) + p (i, true)))
  refine ⟨D, hsub, fun j => p j + f j, ?_, ?_⟩
  · intro j
    have hfix : f (C.symm j) = f j := by simpa using hf (C.symm j)
    have hzero : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [add_add_add_comm, hfix, hzero, add_zero]
    exact through_bits C D P hp j
  · intro i hi
    rw [add_add_add_comm, hchange i hi, add_sub_cancel]

/-- The selected outgoing and incoming edges at one port. -/
def portDegree (C : Equiv.Perm (I × Bool)) (S : Finset (I × Bool)) (j : I × Bool) : ℕ :=
  (if j ∈ S then 1 else 0) + (if C.symm j ∈ S then 1 else 0)

private theorem four_bits : ∀ a b c d : ZMod 2,
    ((a + b = 1 ∧ c + d = 1) ∨
      (a + b = 0 ∧ c + d = 0 ∧ a + c = 1)) →
    ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) +
      ((if c = 1 then 1 else 0) + (if d = 1 then 1 else 0)) : ℕ) = 2 := by
  decide

/-- A minimal set of double rails gives two complementary factors of degree two. -/
theorem factor_bits (C : Equiv.Perm (I × Bool)) (B : Finset I)
    (hb : ∀ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) →
      ∑ j, f j = ∑ i ∈ B, (f (i, false) + f (i, true))) :
    ∃ D ⊆ B, ∃ S : Finset (I × Bool), ∀ P ∈ ({S, Sᶜ} : Finset (Finset (I × Bool))),
      (∀ i, portDegree C P (i, false) + portDegree C P (i, true) = 2) ∧
      (∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1) := by
  obtain ⟨D, hsub, a, hp, hd⟩ := choose_bits C B hb
  let S := univ.filter (fun j => a j = 1)
  have hsum (i : I) : portDegree C S (i, false) + portDegree C S (i, true) = 2 := by
    simp only [portDegree, S, mem_filter, mem_univ, true_and]
    apply four_bits
    by_cases hi : i ∈ D
    · exact Or.inr ⟨by simpa [hi] using hp (i, false),
        by simpa [hi] using hp (i, true), hd i hi⟩
    exact Or.inl ⟨by simpa [hi] using hp (i, false), by simpa [hi] using hp (i, true)⟩
  have heq (j : I × Bool) : (portDegree C S j : ZMod 2) = if j.1 ∈ D then 0 else 1 := by
    have h : ∀ z : ZMod 2, (if z = 1 then 1 else 0 : ZMod 2) = z := by decide
    simp only [portDegree, S, mem_filter, mem_univ, true_and, Nat.cast_add,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, h, hp]
  have hcomp (j : I × Bool) : portDegree C Sᶜ j + portDegree C S j = 2 := by
    simp only [portDegree, mem_compl]
    split_ifs <;> omega
  refine ⟨D, hsub, S, fun P hP => ?_⟩
  rcases mem_insert.mp hP with rfl | h
  · exact ⟨hsum, heq⟩
  rw [mem_singleton.mp h]
  constructor
  · intro i
    have h₁ := hcomp (i, false)
    have h₂ := hcomp (i, true)
    have h₃ := hsum i
    omega
  · intro j
    have hz : (portDegree C Sᶜ j : ZMod 2) + portDegree C S j = 0 := by
      rw [← Nat.cast_add, hcomp, ZMod.natCast_self]
    have hcancel : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact (hcancel _ _ hz).trans (heq j)

#print axioms factor_bits

end
end RailBridge
