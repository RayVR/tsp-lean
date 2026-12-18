import ArmPrice

/-!
# Dual prices from cut lengths

The endpoint and cut prices give a finite lower bound for each arm cost.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cost table from the arm prices. -/
def armCost (k : ℕ) (q : V → ℕ) (L : Multiset (Finset V)) (a b : V) : ℕ :=
  if a = b then 0 else armPrice k q (lengthSum L) a b

/-- The endpoint price at one vertex. -/
def armPotential (k : ℕ) (q : V → ℕ) (a : V) : ℝ :=
  (q a : ℝ) / (2 * k)

/-- The price of one cut in the support. -/
def armSplitWeight (k : ℕ) (L : Multiset (Finset V)) (S : ↥L.toFinset) : ℝ :=
  (L.count (S : Finset V) : ℝ) / (2 * k)

omit [Fintype V] in
/-- The cut multiplicities give the cut length. -/
theorem lengthSum_count (L : Multiset (Finset V)) (a b : V) :
    (lengthSum L a b : ℝ) =
      ∑ S : ↥L.toFinset, (L.count (S : Finset V) : ℝ) * delta S a b := by
  calc
    (lengthSum L a b : ℝ) =
        ∑ S ∈ L.toFinset, (L.count S : ℝ) * delta S a b := by
      unfold lengthSum
      rw [Finset.sum_multiset_map_count]
      simp only [nsmul_eq_mul]
      push_cast
      simp only [cast_across]
    _ = ∑ S : ↥L.toFinset, (L.count (S : Finset V) : ℝ) * delta S a b :=
      Finset.sum_subtype L.toFinset (fun _ => Iff.rfl) _

omit [Fintype V] in
@[simp] theorem armCost_diag (k : ℕ) (q : V → ℕ)
    (L : Multiset (Finset V)) (a : V) :
    armCost k q L a a = 0 := by
  simp [armCost]

omit [Fintype V] in
theorem armCost_symm (k : ℕ) (q : V → ℕ)
    (L : Multiset (Finset V)) (a b : V) :
    armCost k q L a b = armCost k q L b a := by
  by_cases hab : a = b
  · subst b
    simp
  simp [armCost, hab, Ne.symm hab, armPrice, length_symm L a b,
    Nat.add_comm, Nat.add_left_comm]

omit [Fintype V] in
theorem arm_path_weight (k : ℕ) (L : Multiset (Finset V)) (a b : V) :
    (∑ S : ↥L.toFinset, armSplitWeight k L S * delta S a b) =
      (lengthSum L a b : ℝ) / (2 * k) := by
  simp only [armSplitWeight,div_mul_eq_mul_div,← sum_div,← lengthSum_count]

omit [Fintype V] in
/-- The arm prices are not less than the sum of the dual values. -/
theorem arm_dual_bound {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (L : Multiset (Finset V))
    (heven : ∀ a b, Even (lengthSum L a b + q a + q b))
    {a b : V} (hab : a ≠ b) :
    armPotential k q a + armPotential k q b +
        ∑ S : ↥L.toFinset, armSplitWeight k L S * delta S a b ≤
      (armCost k q L a b : ℝ) := by
  have htotal := arm_total hk q (lengthSum L) a b (heven a b)
  have hkreal : (0 : ℝ) < 2 * k := by positivity
  rw [arm_path_weight,armCost,if_neg hab,armPotential,armPotential,← add_div,← add_div]
  apply (div_le_iff₀ hkreal).2
  have hle : q a + q b + lengthSum L a b ≤
      armPrice k q (lengthSum L) a b * (2 * k) := by
    rw [Nat.mul_comm]
    omega
  exact_mod_cast hle

/-- The total dual value is the total arm length divided by the denominator. -/
theorem arm_dual_value {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (L : Multiset (Finset V)) :
    2 * ∑ a, armPotential k q a +
        2 * ∑ S : ↥L.toFinset, armSplitWeight k L S =
      ((L.card + ∑ a, q a : ℕ) : ℝ) / k := by
  have hkreal : (k : ℝ) ≠ 0 := by positivity
  have hcount : (∑ S : ↥L.toFinset, (L.count (S : Finset V) : ℝ)) = L.card := by
    calc
      _ = ∑ S ∈ L.toFinset, (L.count S : ℝ) :=
        (Finset.sum_subtype L.toFinset (fun _ => Iff.rfl) _).symm
      _ = L.card := by exact_mod_cast Multiset.toFinset_sum_count_eq L
  have hq : (∑ a, armPotential k q a) = (∑ a, (q a : ℝ)) / (2 * k) := by
    exact (Finset.sum_div Finset.univ (fun a => (q a : ℝ)) (2 * k)).symm
  have hw : (∑ S : ↥L.toFinset, armSplitWeight k L S) =
      (L.card : ℝ) / (2 * k) := by
    rw [show (∑ S : ↥L.toFinset, armSplitWeight k L S) =
        (∑ S : ↥L.toFinset, (L.count (S : Finset V) : ℝ)) / (2 * k) by
          exact (Finset.sum_div Finset.univ
            (fun S : ↥L.toFinset => (L.count (S : Finset V) : ℝ)) (2 * k)).symm]
    rw [hcount]
  rw [hq, hw]
  push_cast
  field_simp
  ring

theorem armCost_value {x : V → V → ℝ} (hx : SubtourFeasible x) (k : ℕ)
  (q : V → ℕ) (L : Multiset (Finset V)) : objective (fun a b => (armCost k q L a b : ℝ)) x =
    objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) x := by
  unfold objective
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst b
    simp [hx.diag_zero]
  simp [armCost, hab]

#print axioms lengthSum_count
#print axioms armCost_diag
#print axioms armCost_symm
#print axioms arm_dual_bound
#print axioms arm_dual_value

end
end HalfCuts
