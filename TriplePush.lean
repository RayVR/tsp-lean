import TripleWeights

/-!
# Triple weights after contraction

Give the same label to the vertices of one set. Keep distinct labels elsewhere.
For each vertex removed, subtract two units at the triple of that label.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

def cellLabel (S : Finset V) (a : V) : Option {v // v ∉ S} :=
  if h : a ∈ S then none else some ⟨a,h⟩

omit [Fintype V] in
@[simp] theorem cellLabel_none (S : Finset V) (a : V) :
    cellLabel S a = none ↔ a ∈ S := by
  simp [cellLabel]

omit [Fintype V] in
@[simp] theorem cellLabel_some (S : Finset V) (a : V) (b : {v // v ∉ S}) :
    cellLabel S a = some b ↔ a = b.val := by
  by_cases ha : a ∈ S
  · have hne : a ≠ b.val := fun h => b.property (h ▸ ha)
    simp [cellLabel,ha,hne]
  · simp [cellLabel,ha,Subtype.ext_iff]

variable {Z : Type} [DecidableEq Z]

omit [DecidableEq V] in
def triplePush (U : V → V → V → ℝ) (p : V → Z) (i j k : Z) : ℝ :=
  ∑ a, ∑ b, ∑ c, if p a = i ∧ p b = j ∧ p c = k then U a b c else 0

omit [DecidableEq V] in
theorem push_arms (ha : ∀ a b c, U a b c = U a c b) (p : V → Z) (i j k : Z) :
    triplePush U p i j k = triplePush U p i k j := by
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [ha]
  simp only [and_comm,and_left_comm,and_assoc]

omit [DecidableEq V] in
theorem push_centers (hc : ∀ a b c, U a b c = U b a c) (p : V → Z) (i j k : Z) :
    triplePush U p i j k = triplePush U p j i k := by
  unfold triplePush
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [hc]
  simp only [and_left_comm]

omit [DecidableEq V] in
theorem push_payment [Fintype Z] (U : V → V → V → ℝ) (p : V → Z)
    (f : Z → Z → Z → ℝ) :
    payment (triplePush U p) f = payment U (fun a b c => f (p a) (p b) (p c)) := by
  let g := fun (i j k : Z) (a b c : V) =>
    if p a = i ∧ p b = j ∧ p c = k then f i j k else 0
  have hex (i j k : Z) : f i j k * triplePush U p i j k = payment U (g i j k) := by
    simp only [payment,g,triplePush,Finset.mul_sum,mul_ite,ite_mul,mul_zero,zero_mul]
  have hsum : (∑ i, ∑ j, ∑ k, payment U (g i j k)) =
      payment U (fun a b c => ∑ i, ∑ j, ∑ k, g i j k a b c) := by
    simp_rw [payment_sum]
  unfold payment at *
  simp only [hex]
  rw [hsum]
  simp [g,ite_and,sum_ite_irrel]

/-- Remove `k` vertices from one contracted label. -/
def cellReduction (U : V → V → V → ℝ) (S : Finset V) (k : ℕ)
    (i j l : Option {v // v ∉ S}) : ℝ :=
  triplePush U (cellLabel S) i j l -
    if i = none ∧ j = none ∧ l = none then 2 * (k : ℝ) else 0

theorem cellReduction_nonneg (hu : TripleWeights U) {S : Finset V} {k : ℕ}
    (hm : 2 * (k : ℝ) ≤ tripleMass U S)
    (i j l : Option {v // v ∉ S}) : 0 ≤ cellReduction U S k i j l := by
  apply sub_nonneg.mpr
  split
  · next h =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      simpa only [triplePush, cellLabel_none, ite_and, sum_ite_irrel,
        sum_const_zero, sum_ite_mem, univ_inter, Nat.cast_ofNat,
        Nat.cast_mul] using hm
  · unfold triplePush
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
    split
    · exact hu.nonneg _ _ _
    · exact le_rfl

theorem cellReduction_arms (hu : TripleWeights U) (S : Finset V) (k : ℕ)
    (i j l : Option {v // v ∉ S}) :
    cellReduction U S k i j l = cellReduction U S k i l j := by
  unfold cellReduction
  rw [push_arms hu.arms]
  simp only [and_comm, and_left_comm, and_assoc]

theorem cellReduction_centers (hu : TripleWeights U) (S : Finset V) (k : ℕ)
    (i j l : Option {v // v ∉ S}) :
    cellReduction U S k i j l = cellReduction U S k j i l := by
  unfold cellReduction
  rw [push_centers hu.centers]
  simp only [and_left_comm]

theorem cellReduction_diag (hu : TripleWeights U) (S : Finset V) (k : ℕ)
    (i : Option {v // v ∉ S}) (j : {v // v ∉ S}) :
    cellReduction U S k i (some j) (some j) = 0 := by
  simp [cellReduction, triplePush, ite_and, sum_ite_irrel, hu.diag]

theorem cellReduction_payment (U : V → V → V → ℝ) (S : Finset V) (k : ℕ)
    (f : Option {v // v ∉ S} → Option {v // v ∉ S} →
      Option {v // v ∉ S} → ℝ) :
    payment (cellReduction U S k) f =
      payment U (fun a b c => f (cellLabel S a) (cellLabel S b) (cellLabel S c)) -
        2 * k * f none none none := by
  rw [← push_payment U (cellLabel S) f]
  simp [payment, cellReduction, mul_sub, ite_and, sum_ite_irrel,
    sum_sub_distrib, mul_comm, mul_left_comm]

theorem cellReduction_zero (U : V → V → V → ℝ) (S : Finset V) (k : ℕ)
    (hm : tripleMass U S = 2 * (k : ℝ)) :
    cellReduction U S k none none none = 0 := by
  simp only [cellReduction, if_pos, and_self, sub_eq_zero]
  simpa only [triplePush, cellLabel_none, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_mem, univ_inter, Nat.cast_ofNat,
    Nat.cast_mul] using hm

#print axioms cellReduction_payment
end
end FractionalCuts
