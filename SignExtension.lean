import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A new sign with two specified products

A weighted list of sign vectors has pairwise mean products of
absolute value at most one third. Prescribe either sign of one third
for the product mean with each of up to two old signs.
-/

namespace RailBridge.Signs
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype J] {p : J → ℚ} {x : I → J → ℚ}

def productMean (p u v : J → ℚ) : ℚ :=
  ∑ j, p j * (u j * v j)

theorem productMean_comm (p u v : J → ℚ) : productMean p u v = productMean p v u := by
  unfold productMean
  simp only [mul_comm (u _) (v _)]

private theorem diagonal (h : ∑ j, p j = 1) {u : J → ℚ} (hu : ∀ j, |u j| = 1) :
    productMean p u u = 1 := by
  unfold productMean
  simpa only [← sq,← sq_abs (u _),hu,one_pow,mul_one] using h

private theorem productMean_add (p u v z : J → ℚ) (a b : ℚ) :
    productMean p (fun j => a * u j + b * v j) z =
      a * productMean p u z + b * productMean p v z := by
  unfold productMean
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem productMean_bound (h : ∑ j, p j = 1) {S : Finset I}
    (hs : ∀ i ∈ S, ∀ j, |x i j| = 1)
    (hb : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → |productMean p (x i) (x k)| ≤ 1/3)
    (a b : I) (ha : a ∈ S) (hb' : b ∈ S)
    (s : I → ℚ) (hu : |s a| = 1/3) (hv : |s b| = 1/3) :
    ∃ m : J → ℚ, (∀ j, |m j| ≤ 1) ∧
      (∀ i ∈ S, |productMean p m (x i)| ≤ 1/3) ∧
      productMean p m (x a) = s a ∧ productMean p m (x b) = s b := by
  let u := 3 * s a
  let v := 3 * s b
  have h₁ : |u| = 1 := by norm_num [u,abs_mul,hu]
  have h₂ : |v| = 1 := by norm_num [v,abs_mul,hv]
  have ha' := diagonal h (hs a ha)
  have hb'' := diagonal h (hs b hb')
  let r := productMean p (x a) (x b)
  let d := 3 * (1 + u*v*r)
  have hd : 2 ≤ d := by
    by_cases he : a = b
    · have huv : v = u := by simp [v,u,he]
      have hr : r = 1 := by rw [show r = productMean p (x a) (x b) from rfl,← he,ha']
      rw [show d = 3 * (1 + u*v*r) from rfl,huv,← sq,← sq_abs u,h₁,hr]
      norm_num
    have hr : |u*v*r| ≤ 1/3 := by
      rw [abs_mul,abs_mul,h₁,h₂,one_mul,one_mul]
      exact hb a ha b hb' he
    unfold d
    linarith only [(abs_le.mp hr).1]
  have hd' : 0 < d := by linarith only [hd]
  let m j := (u/d) * x a j + (v/d) * x b j
  have ht (c e : ℚ) (hc : |c| = 1) (he : |e| = 1) :
      |c/d| + |e/d| ≤ 1 := by
    rw [abs_div,abs_div,hc,he,abs_of_pos hd',← add_div,div_le_iff₀ hd']
    linarith only [hd]
  have hm (i) : productMean p m (x i) = u/d * productMean p (x a) (x i) +
      v/d * productMean p (x b) (x i) := productMean_add _ _ _ _ _ _
  have hma : productMean p m (x a) = s a := by
    rw [hm,ha',productMean_comm p (x b)]
    change u/d * 1 + v/d * r = s a
    have hsq : u^2 = 1 := by rw [← sq_abs u,h₁,one_pow]
    have : s a = u/3 := by unfold u; ring
    rw [this]
    field_simp
    unfold d
    linear_combination -3 * v * r * hsq
  have hmb : productMean p m (x b) = s b := by
    rw [hm,hb'']
    change u/d * r + v/d * 1 = s b
    have hsq : v^2 = 1 := by rw [← sq_abs v,h₂,one_pow]
    have : s b = v/3 := by unfold v; ring
    rw [this]
    field_simp
    unfold d
    linear_combination -3 * u * r * hsq
  refine ⟨m,fun j => ?_,fun i hi => ?_,hma,hmb⟩
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,hs a ha,hs b hb',mul_one,mul_one]
    exact ht u v h₁ h₂
  by_cases hia : a = i
  · rw [← hia,hma,hu]
  by_cases hib : b = i
  · rw [← hib,hmb,hv]
  rw [hm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hb a ha i hi hia) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hb b hb' i hi hib) (abs_nonneg _))).trans
  rw [← add_mul]
  exact mul_le_of_le_one_left (by norm_num) (ht u v h₁ h₂)

/-- Select the conditional mean of the extra sign in each old state.
The two requested values can have opposite signs. -/
theorem extend_mean (h : ∑ j, p j = 1) {S T : Finset I}
    (hs : ∀ i ∈ S, ∀ j, |x i j| = 1)
    (hb : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → |productMean p (x i) (x k)| ≤ 1/3)
    (s : I → ℚ) (ht : T ⊆ S) (hc : T.card ≤ 2) (hv : ∀ i ∈ T, |s i| = 1/3) :
    ∃ m : J → ℚ, (∀ j, |m j| ≤ 1) ∧ (∀ i ∈ S, |productMean p m (x i)| ≤ 1/3) ∧
      ∀ i ∈ T, productMean p m (x i) = s i := by
  by_cases he : T = ∅
  · subst T
    refine ⟨fun _ => 0,by simp,?_,by simp⟩
    intro i _
    norm_num [productMean]
  have hex : ∃ a b, T = {a,b} := by
    by_cases h2 : T.card = 2
    · obtain ⟨a,b,_,hab⟩ := card_eq_two.mp h2
      exact ⟨a,b,hab⟩
    have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    obtain ⟨a,ha⟩ := card_eq_one.mp (show T.card = 1 by omega)
    exact ⟨a,a,by simp [ha]⟩
  obtain ⟨a,b,rfl⟩ := hex
  have ha : a ∈ ({a,b} : Finset I) := by simp
  have hb' : b ∈ ({a,b} : Finset I) := by simp
  obtain ⟨m,hm,hu,h₁,h₂⟩ :=
    productMean_bound h hs hb a b (ht ha) (ht hb') s (hv a ha) (hv b hb')
  exact ⟨m,hm,hu,by simp [h₁,h₂]⟩

#print axioms extend_mean

end
end RailBridge.Signs
