import HubColors
import ThreePhases

/-!
# Two equalities of labels suffice

The special lanes have equal total demand. Two prefixes of the
changes between one lane and the center also have equal demand.
Then each cycle of the selected permutation has zero total demand.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

open Transport
variable {K I : Type} [Fintype K]

/-- The sum for a whole lane. -/
def total (d : Option K × Time K → I → 𝔽) (i : K) := ∑ t, d (some i,t)

/-- The sum for two lanes through the indicated time, inclusive. -/
def initial (d : Option K × Time K → I → 𝔽) (i : K) (a : Time K) :=
  ∑ t, if t ≤ a then d (some i,t) + d (none,t) else 0

variable [DecidableEq K] {d : Option K × Time K → I → 𝔽} {i j k : K} {a b : Time K}

omit [DecidableEq K] in
private theorem interval_zero (ha : a < b) (he : initial d i a = initial d i b) (l : I) :
    (∑ t, if a < t ∧ t ≤ b then d (some i,t) l + d (none,t) l else 0) = 0 := by
  have hh : initial d i a + initial d i b = 0 := by
    funext s
    rw [he,Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]
  apply_fun (fun z => z l) at hh
  simp only [initial,← sum_add_distrib,sum_apply,Pi.add_apply,ite_apply,Pi.zero_apply] at hh
  refine Eq.trans (sum_congr rfl fun t _ => ?_) hh
  by_cases ht : t ≤ a
  · simp [ht,ht.trans ha.le,not_lt.mpr ht,CharTwo.add_self_eq_zero]
  simp [ht,lt_of_not_ge ht]

private theorem pair_sum (w : Option K → 𝔽) {x y : Option K}
    (h : x ≠ y) (p q : 𝔽) :
    (∑ z, w z * if z = x ∨ z = y then p else q) =
      (∑ z, w z) * q + (w x + w y) * (p + q) := by
  have he (z : Option K) : w z * (if z = x ∨ z = y then p else q) =
      w z * q + ((if z = x then w z else 0) + (if z = y then w z else 0)) * (p + q) := by
    by_cases hx : z = x
    · subst z
      simp only [h,if_true,if_false,true_or,add_zero]
      rw [mul_add,add_comm (w x * q),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    by_cases hy : z = y
    · subst z
      simp only [hx,if_true,if_false,or_true,zero_add]
      rw [mul_add,add_comm (w y * q),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    simp [hx,hy]
  simp only [he,sum_add_distrib,← sum_mul,sum_ite_eq',mem_univ,if_true]

private theorem profile_sum (hd : ∑ v, d v = 0) (ha : a < b)
    (hik : i ≠ k) (ht : total d i = total d k) (he : initial d i a = initial d i b)
    {f : Option K × Time K → 𝔽} (p q : 𝔽)
    (hf : ∀ x t, f (x,t) = if a < t ∧ t ≤ b then
        (if x = none ∨ x = some k then p else q) else
        (if x = some i ∨ x = some k then p else q)) (l : I) :
    (∑ v, d v l * f v) = 0 := by
  have hz : (∑ t, ∑ x, d (x,t) l) = 0 := by
    rw [Fintype.sum_prod_type_right] at hd
    simpa only [sum_apply,Pi.zero_apply] using congrFun hd l
  have ht' : (∑ t, (d (some i,t) l + d (some k,t) l)) = 0 := by
    have hh : total d i + total d k = 0 := by
      funext s
      rw [ht,Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]
    simpa only [total,Pi.add_apply,Pi.zero_apply,sum_apply,sum_add_distrib] using congrFun hh l
  have hs (t : Time K) : (∑ x, d (x,t) l * f (x,t)) =
      (∑ x, d (x,t) l) * q +
        (d (some i,t) l + d (some k,t) l +
          if a < t ∧ t ≤ b then d (some i,t) l + d (none,t) l else 0) * (p + q) := by
    simp only [hf]
    by_cases hv : a < t ∧ t ≤ b
    · simp only [if_pos hv]
      rw [pair_sum (fun x => d (x,t) l) (show none ≠ some k by simp)]
      have hh (u v w : 𝔽) : u + v + (u + w) = w + v := by
        rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm]
      rw [hh]
    simp only [if_neg hv,add_zero]
    exact pair_sum (fun x => d (x,t) l) (show some i ≠ some k by simp [hik]) p q
  rw [Fintype.sum_prod_type_right]
  simp only [hs,sum_add_distrib,← sum_mul,hz,interval_zero ha he,zero_mul,zero_add,add_zero]
  rw [← sum_add_distrib,ht',zero_mul]


/-- The label test is simultaneous for all coordinates and all invariant functions. -/
theorem route_balanced (hd : ∑ v, d v = 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : front (i,j) < front (i,k)) (ht : total d i = total d k)
    (he : initial d i (front (i,j)) = initial d i (front (i,k))) :
    BalancedOn (route (front (i,j)) (front (i,k)) (rear (i,k))) d := by
  intro l f hf
  have hb := front_lt_rear (i,k) (i,k)
  have hc := rear_lt_last (i,k)
  have hs := route_return ha hb hc hf
  simp only [change_front,change_rear,if_neg hik] at hs
  obtain ⟨hp,hx,hy⟩ := hub_colors (f := fun w => f (w,0)) hij hik hjk hs
  have hg : ∀ w, f (changeLane (front (i,k)) (changeLane (front (i,j)) w),0) =
      f (w,0) := by simpa only [change_front] using hp
  refine profile_sum hd ha hik ht he (f (some i,0)) (f (none,0)) ?_ l
  intro x t
  rw [route_profile ha hb hc hf hg,change_front,hy x,hx x]

#print axioms route_balanced

end
end RailBridge.Lanes
