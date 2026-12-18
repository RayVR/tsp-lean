import ArmDetour
import PhaseOptimum

/-!
# A test that uses only leaf remainders

A rounded inequality holds on the full subtour polytope when the
internal length and the leaf remainders total at most four periods.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem four_periods (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hsmall : L.card + ∑ v, q v % k ≤ 4 * k) :
    (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) x := by
  let C := armPrice k q (lengthSum L)
  let p (v : V) := q v / k
  have htotal : ∑ v, q v = (∑ v, q v % k) + k * ∑ v, p v := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_congr rfl fun v _ => (Nat.mod_add_div _ _).symm
  have hbound : (L.card + ∑ v, q v) ⌈/⌉ k ≤ (∑ v, p v) + 4 := by
    rw [ceilDiv_le_iff_le_mul hk,htotal,mul_add,mul_comm k 4]
    omega
  by_contra! hf
  have hprice : objective (fun i j => (C i j : ℝ)) x < (∑ v, (p v : ℝ)) + 4 :=
    lt_of_lt_of_le hf (by exact_mod_cast hbound)
  have hs (i j : V) : (C i j : ℤ) = (C j i : ℤ) :=
    congrArg (Nat.cast : ℕ → ℤ) (arm_symmetric k L q i j)
  have hp (i j l : V) (_ : i ≠ j) (_ : i ≠ l) :
      (p i : ℤ) ≤ (C i j : ℤ) + (C i l : ℤ) - (C j l : ℤ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast arm_detour hk L q he i j l
  obtain ⟨a,l,ht,hc⟩ := hx.small_residual hn (fun i j => (C i j : ℤ)) hs
    (fun i => (p i : ℤ)) hp (by simpa using hprice)
  simp only [Int.cast_natCast] at hc
  exact (not_lt.mpr (arm_tour_bound hk L q hm he hn ht)) (hc.trans_lt hf)

#print axioms four_periods
end
end HalfCuts
