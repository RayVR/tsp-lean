import ArmDetour
import PhaseOptimum

/-!
# A test that uses only leaf remainders

A rounded inequality holds on the full subtour polytope when the
internal length and the leaf remainders total at most four periods.
A triple projection permits five periods.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

private theorem periods {m : ℕ} (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hsmall : L.card + ∑ v, q v % k ≤ m * k)
    (hround : ∀ (c : V → V → ℤ), (∀ a b, c a b = c b a) → ∀ p : V → ℤ,
      (∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l) →
      objective (fun i j => (c i j : ℝ)) x < (∑ i, (p i : ℝ)) + m →
      ∃ a l, TSPRealTours.IsTour a l ∧ TSPRealTours.pathCost (fun i j => (c i j : ℝ)) a l a ≤
        objective (fun i j => (c i j : ℝ)) x) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) x := by
  let C := armPrice k q (lengthSum L)
  let p (v : V) := q v / k
  have htotal : ∑ v, q v = (∑ v, q v % k) + k * ∑ v, p v := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_congr rfl fun v _ => (Nat.mod_add_div _ _).symm
  have hbound : (L.card + ∑ v, q v) ⌈/⌉ k ≤ (∑ v, p v) + m := by
    rw [ceilDiv_le_iff_le_mul hk,htotal,mul_add,mul_comm k m]
    omega
  by_contra! hf
  have hprice : objective (fun i j => (C i j : ℝ)) x < (∑ v, (p v : ℝ)) + m :=
    lt_of_lt_of_le hf (by exact_mod_cast hbound)
  have hs (i j : V) : (C i j : ℤ) = (C j i : ℤ) :=
    congrArg (Nat.cast : ℕ → ℤ) (arm_symmetric k L q i j)
  have hp (i j l : V) (_ : i ≠ j) (_ : i ≠ l) :
      (p i : ℤ) ≤ (C i j : ℤ) + (C i l : ℤ) - (C j l : ℤ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast arm_detour hk L q he i j l
  obtain ⟨a,l,ht,hc⟩ := hround (fun i j => (C i j : ℤ)) hs
    (fun i => (p i : ℤ)) hp (by simpa using hprice)
  simp only [Int.cast_natCast] at hc
  exact (not_lt.mpr (arm_tour_bound hk L q hm he hn ht)) (hc.trans_lt hf)

theorem four_periods (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hsmall : L.card + ∑ v, q v % k ≤ 4 * k) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) x := by
  refine periods hn hk L q hm he hsmall ?_
  intro c hc p hp hf
  norm_num at hf
  exact hx.small_residual hn c hc p hp (by linarith)

theorem five_periods {U : V → V → V → ℝ} (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hsmall : L.card + ∑ v, q v % k ≤ 5 * k) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used U) := by
  refine periods hn hk L q hm he hsmall ?_
  intro c hc p hp hf
  exact hu.small_residual hn c hc p hp (by simpa using hf)

#print axioms four_periods
#print axioms five_periods
end
end HalfCuts
