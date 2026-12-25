import BridgeMixture
import BridgeOffsets

/-!
# Costs of one direction before reversal

A bridge replaces two end steps by two shortcuts. The step terms cancel
in the sum over all ports. Only a difference of opposite shortcuts and the
internal path terms remain.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset CircuitSwitch TSPRealTours

variable {I J : Type} {R : Equiv.Perm (I × Bool)} {n k : ℕ}

noncomputable section

/-- The extra cost at one port before the two opposite shortcuts enter. -/
def endCost (R : Equiv.Perm (I × Bool)) (D : I × Bool → ℕ)
    (c : City I (n+2) → City I (n+2) → ℝ) (p : I × Bool) : ℝ :=
  3 * ((D p : ℝ) + D (R.symm p)) * c (tip _ p) (inner n p) -
    6 * D p * c (inner n p) (tip _ (R p))

/-- The excess after the bridges enter. -/
def excess [Fintype I] (R : Equiv.Perm (I × Bool)) (D : I × Bool → ℕ)
    (c : City I (n+2) → City I (n+2) → ℝ) : ℝ :=
  ∑ p, 3 * (D p : ℝ) * (c (inner n (R p)) (tip _ p) - c (inner n p) (tip _ (R p)))

theorem excess_add [Fintype I] (R : Equiv.Perm (I × Bool)) (D : I × Bool → ℕ)
    (c : City I (n+2) → City I (n+2) → ℝ) :
    excess R D c + excess R.symm (fun p => D (R.symm p)) c = 0 := by
  unfold excess
  conv_lhs =>
    rhs
    rw [← Equiv.sum_comp R]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun p _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

theorem bridge_sum [Fintype I] (R : Equiv.Perm (I × Bool)) (D : I × Bool → ℕ)
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ u v, c u v = c v u) :
    (∑ p, endCost R D c p) + (∑ p, 3 * (D p : ℝ) * pairDelta (bridgeSite R n p) c) =
      excess R D c := by
  let f (p : I × Bool) := 3 * (D (R.symm p) : ℝ) * c (tip _ p) (inner n p)
  have hzero : (∑ p, (f p - f (R p))) = 0 := by
    rw [sum_sub_distrib,Equiv.sum_comp,sub_self]
  rw [← sum_add_distrib,← add_zero (excess R D c),← hzero,excess,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold endCost f
  rw [bridge_delta _ _ hs,Equiv.symm_apply_apply]
  ring

variable [Fintype J]

theorem path_total (hJ : Fintype.card J = 9*k) (d : J → CapRow R)
    (D : I × Bool → ℕ) (i : I) (t : ℕ) (q : Bool → ℕ)
    (hu : ∑ j, (d j).u i = 6*k + 6*t)
    (hq : ∀ b, q b + D (i,b) = t + D (R.symm (i,b)))
    (hx : ∀ b, ∑ j, (d j).x (i,b) = 3*k + 3*q b)
    (hy : ∀ b, (∑ j, (d j).y (i,b)) + 3*q b + 6*D (i,b) = 3*k)
    (c : City I (n+2) → City I (n+2) → ℝ) (hs : ∀ u v, c u v = c v u) :
    (∑ j, (d j).price c i) + (∑ a ∈ range (n+2), (demand n t q a : ℝ) * shift R c i a) =
      3 * k * (2 * steps c i + skips c i) +
      (∑ b : Bool, 3 * k * (c (tip _ (i,b)) (tip _ (R (i,b))) +
        c (inner n (i,b)) (tip _ (R (i,b))))) +
      (∑ b : Bool, endCost R D c (i,b)) + offset R c i t q := by
  have hu' : (∑ j, ((d j).u i : ℝ)) = 6*k + 6*t := by exact_mod_cast hu
  have hx' (b) : (∑ j, ((d j).x (i,b) : ℝ)) = 3*k + 3*q b := by exact_mod_cast hx b
  have hy' (b) : (∑ j, ((d j).y (i,b) : ℝ)) = 3*k - 6*D (i,b) - 3*q b := by
    apply eq_sub_of_add_eq
    apply eq_sub_of_add_eq
    exact_mod_cast hy b
  have hq' (b) : (q b : ℝ) = t + (D (R.symm (i,b)) : ℝ) - D (i,b) := by
    apply eq_sub_of_add_eq
    exact_mod_cast hq b
  unfold offset
  rw [shift_sum R c hs]
  simp only [fun j => (d j).price_eq c hs i,Fintype.sum_bool,sum_add_distrib,← sum_mul,
    sum_sub_distrib,hu',hx',hy',sum_const,card_univ,hJ,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,capChange,endCost,hq']
  ring

#print axioms path_total
#print axioms bridge_sum
#print axioms excess_add

end

end RailBridge.Subdivision.Triangles.CapRow
