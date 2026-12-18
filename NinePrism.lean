import SharpCombCost
import DetourMetric

namespace NinePrism

open Finset FractionalCuts TSPRealTours CutObjectives SelectedCutTours
noncomputable section

abbrev City := Fin 3 × Bool

/-- Rungs cost one, horizontal edges cost two, and diagonal edges cost three. -/
def d (u v : City) : ℕ :=
  (if u.2 = v.2 then 0 else 1) + 2 * (if u.1 = v.1 then 0 else 1)

def realD (u v : City) : ℝ := d u v

def priceNat (u : City) : ℕ := if u.2 then 1 else 0

def price (u : City) : ℤ := priceNat u

def c (u v : City) : ℤ :=
  if u = v then 0 else ((d u v + priceNat u + priceNat v) / 2 : ℕ)

def realC (u v : City) : ℝ := c u v

theorem d_eq_sharpCost (u v : City) : realD u v = sharpCost u v := by
  simp [realD, d, sharpCost]

theorem d_symm (u v : City) : d u v = d v u := by
  simp only [d, eq_comm (a := u.1), eq_comm (a := u.2)]

theorem d_diag (u : City) : d u u = 0 := by
  simp [d]

theorem d_triangle (u v w : City) : d u w ≤ d u v + d v w := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  rcases w with ⟨k, e⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> cases a <;> cases b <;> cases e <;>
    norm_num [d]

theorem d_parity (u v : City) :
    d u v % 2 = if u.2 = v.2 then 0 else 1 := by
  unfold d
  by_cases hrow : u.2 = v.2 <;> by_cases hcol : u.1 = v.1 <;> simp [hrow, hcol]

private theorem shift_step (u v : City) :
    (∑ i : Fin 3,
      if (!CombGap.sameColumn i u && CombGap.sameColumn i v) then (1 : ℕ) else 0) =
      if u.1 = v.1 then 0 else 1 := by
  by_cases h : u.1 = v.1
  · simp [CombGap.sameColumn, h]
  rw [Finset.sum_eq_single v.1]
  · simp [CombGap.sameColumn, h]
  · intro i _ hi
    simp [CombGap.sameColumn, Ne.symm hi]
  · simp

private theorem shifts_cons (u v : City) (l : List City) (z : City) :
    CombGap.shifts u (v :: l) z =
      (if u.1 = v.1 then 0 else 1) + CombGap.shifts v l z := by
  simp only [CombGap.shifts, SelectedCutTours.up, Finset.sum_add_distrib, shift_step]

private theorem shifts_nil (u v : City) :
    CombGap.shifts u [] v = if u.1 = v.1 then 0 else 1 := by
  simp only [CombGap.shifts, SelectedCutTours.up, shift_step]

theorem path_identity (r : City) (l : List City) (z : City) :
    pathCost realD r l z =
      ((SelectedCutTours.crossing Prod.snd r l z + 2 * CombGap.shifts r l z : ℕ) : ℝ) := by
  induction l generalizing r with
  | nil => simp [pathCost, realD, d, shifts_nil, SelectedCutTours.crossing]
  | cons u l ih =>
      rw [pathCost, ih, shifts_cons, SelectedCutTours.crossing]
      simp only [realD, d, bne_iff_ne, ite_not, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      ring

theorem fractional_nine :
    ∃ x : City → City → ℝ, SubtourFeasible x ∧ objective realD x = 9 := by
  refine ⟨CombGap.point, CombGap.feasible, ?_⟩
  rw [show realD = sharpCost from funext fun u => funext fun v => d_eq_sharpCost u v]
  have h := sharp_point (I := Fin 3)
  norm_num at h
  exact h

theorem tour_ten {r : City} {l : List City} (ht : IsTour r l) :
    10 ≤ pathCost realD r l r := by
  rw [path_identity]
  exact_mod_cast (CombGap.comb (I := Fin 3) (by decide) ht)

theorem c_symm (u v : City) : c u v = c v u := by
  unfold c
  rw [d_symm]
  by_cases h : u = v
  · subst v
    simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 2
    omega

theorem c_formula {u v : City} (h : u ≠ v) :
    2 * c u v = (d u v : ℤ) + price u + price v := by
  rcases u with ⟨i, b⟩
  rcases v with ⟨j, e⟩
  fin_cases i <;> fin_cases j <;> cases b <;> cases e <;>
    norm_num [c, d, price, priceNat] at h ⊢

theorem detour_bound (i j l : City) (hij : i ≠ j) (hil : i ≠ l) :
    price i ≤ c i j + c i l - c j l := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  rcases l with ⟨l, e⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> cases a <;> cases b <;> cases e <;>
    norm_num [c, d, price, priceNat] at hij hil ⊢

theorem detour_eq (u v : City) : detourPrice c price u v = d u v := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> cases a <;> cases b
  all_goals norm_num [detourPrice, c, d, price, priceNat]
  all_goals decide

theorem fractional_c_value :
    objective realC CombGap.point = (∑ u : City, (price u : ℝ)) + 9 / 2 := by
  have hv := detour_value (V := City) (by decide) c c_symm price detour_bound CombGap.feasible
  have hd : (fun u v => (detourPrice c price u v : ℝ)) = realD := by
    funext u v
    rw [detour_eq]
    rfl
  rw [hd] at hv
  have h9 : objective realD CombGap.point = 9 := by
    rw [show realD = sharpCost from funext fun u => funext fun v => d_eq_sharpCost u v]
    have h := sharp_point (I := Fin 3)
    norm_num at h
    exact h
  rw [h9] at hv
  change objective (fun u v => (c u v : ℝ)) CombGap.point = _
  linarith

theorem tour_c_lower {r : City} {l : List City} (ht : IsTour r l) :
    (∑ u : City, (price u : ℝ)) + 5 ≤ pathCost realC r l r := by
  obtain ⟨x, hx, _, hobj⟩ := tour_point ht
  have hv := detour_value (V := City) (by decide) c c_symm price detour_bound hx
  have hd : (fun u v => (detourPrice c price u v : ℝ)) = realD := by
    funext u v
    rw [detour_eq]
    rfl
  rw [hd] at hv
  change objective realD x = 2 * (objective realC x - ∑ a, (price a : ℝ)) at hv
  rw [hobj realD (fun u v => by simpa [realD] using congrArg Nat.cast (d_symm u v)),
    hobj realC (fun u v => by simp only [realC, c_symm])] at hv
  linarith [tour_ten ht]

#print axioms d_symm
#print axioms d_triangle
#print axioms d_parity
#print axioms fractional_nine
#print axioms tour_ten
#print axioms detour_bound
#print axioms detour_eq
#print axioms fractional_c_value
#print axioms tour_c_lower

end
end NinePrism
