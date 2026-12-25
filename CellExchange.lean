import RepairIngleton
import RepairTriangle

/-!
# The repair price after a color change

Two partitions of the edges give four cells. A single initial color gives
two discounts. The first measures the gain from the two possible changes.
The second measures how much the two cells connect the same vertices.
The discounts can use different initial colors.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {G : E → V × V} {w : E → ℝ}

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem cell_discounts (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (S : Finset E) (Y : E → Bool) :
    (∑ b, fee G w (S ∪ color Y b)) ≤ fee G w S ∧
    (∑ b, fee G w (S ∩ color Y b)) ≤ fee G w ∅ + fee G w S := by
  have hi : (S ∪ color Y true) ∩ (S ∪ color Y false) = S := by
    ext e
    cases h : Y e <;> simp [color,h]
  have hu : (S ∪ color Y true) ∪ (S ∪ color Y false) = univ := by
    ext e
    cases h : Y e <;> simp [color,h]
  have hj : (S ∩ color Y true) ∩ (S ∩ color Y false) = ∅ := by
    ext e
    cases h : Y e <;> simp [color,h]
  have hv : (S ∩ color Y true) ∪ (S ∩ color Y false) = S := by
    ext e
    cases h : Y e <;> simp [color,h]
  constructor
  · simpa only [Fintype.sum_bool,hi,hu,fee_zero hall hw,add_zero] using
      cross_fee (w := w) hall (S ∪ color Y true) (S ∪ color Y false)
  · simpa only [Fintype.sum_bool,hj,hv] using
      cross_fee (w := w) hall (S ∩ color Y true) (S ∩ color Y false)

/-- The two discounts can each use the color that gives the larger saving. -/
theorem repair_exchange (hall : Connected G univ) (x Y : E → Bool) (a b : Bool)
    (hw : ∀ e, 0 ≤ w e) :
    let R (y : E → Bool) := ∑ c, fee G w (color y c)
    R (fun e => x e ^^ Y e) + R Y +
        (fee G w (color x a) - ∑ c, fee G w (color x a ∪ color Y c)) +
        (fee G w ∅ + fee G w (color x b) - ∑ c, fee G w (color x b ∩ color Y c)) ≤
      fee G w ∅ + R x := by
  intro R
  let z (e : E) := x e ^^ Y e
  have hx : R x = fee G w (color x a) + fee G w (color x (!a)) := by
    cases a <;> simp [R,Fintype.sum_bool,add_comm]
  have hz : R z = fee G w (color z ((!a) ^^ true)) + fee G w (color z ((!a) ^^ false)) := by
    cases a <;> simp [R,Fintype.sum_bool,add_comm]
  change R z + _ + _ + _ ≤ _
  rw [hx,hz]
  simp only [R,Fintype.sum_bool]
  by_cases h : b = a
  · subst b
    let A := color x a ∩ color Y true
    let B := color x a ∩ color Y false
    let C := color x (!a) ∩ color Y true
    let D := color x (!a) ∩ color Y false
    have he : A ∪ B = color x a ∧ A ∪ C = color Y true ∧
        A ∪ D = color z ((!a) ^^ false) ∧ B ∪ C = color z ((!a) ^^ true) ∧
        B ∪ D = color Y false ∧ A ∪ B ∪ C = color x a ∪ color Y true ∧
        A ∪ B ∪ D = color x a ∪ color Y false ∧ C ∪ D = color x (!a) := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ext e <;>
        cases a <;> cases hx : x e <;> cases hy : Y e <;> simp [A,B,C,D,z,color,hx,hy]
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := he
    have hI := fee_ingleton hall hw A B C D
    rw [h₆,h₇,h₁,h₂,h₃,h₄,h₅,h₈] at hI
    dsimp only [A,B] at hI
    linarith only [hI]
  have hb : b = !a := by cases a <;> cases b <;> simp_all
  rw [hb]
  have hh (c) := cross_fee (w := w) hall (color Y c) (color z ((!a) ^^ c))
  have hi (c) : color Y c ∩ color z ((!a) ^^ c) = color x (!a) ∩ color Y c := by
    ext e
    cases a <;> cases c <;> cases hx : x e <;> cases hy : Y e <;> simp [z,color,hx,hy]
  have hu (c) : color Y c ∪ color z ((!a) ^^ c) = color x a ∪ color Y c := by
    ext e
    cases a <;> cases c <;> cases hx : x e <;> cases hy : Y e <;> simp [z,color,hx,hy]
  simp only [hi,hu] at hh
  linarith only [hh true,hh false]

/-- Half the combined credit of the two initial colors reduces the
bound on the price increase. Select the second discount independently. -/
theorem half_credit (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (x y : E → Bool) (b : Bool) :
    let R (t : E → Bool) := ∑ a, fee G w (color t a)
    let J := ∑ c, ∑ a, fee G w (color x a ∪ color y c)
    let I := fee G w ∅ + fee G w (color x b) - ∑ c, fee G w (color x b ∩ color y c)
    2 * (R (fun e => x e ^^ y e) + I) + 2 * R y ≤ 2 * fee G w ∅ + R x + J := by
  have ht := repair_exchange hall x y true b hw
  have hf := repair_exchange hall x y false b hw
  simp only [Fintype.sum_bool] at ht hf ⊢
  linarith only [ht,hf]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
/-- Unit prices on the paid set give exactly the component deficit. -/
theorem fee_paid_set (hall : Connected G univ) (P X : Finset E) :
    fee G (fun e => if e ∈ P then (1:ℝ) else 0) X = (repairRank G X P : ℝ) := by
  let u (e : E) : ℝ := if e ∈ P then 1 else 0
  refine le_antisymm ?_ ?_
  · have hu := fee_purchase hall (w := u) (fun e => ite_nonneg zero_le_one le_rfl) X Pᶜ
    rw [sum_eq_zero (fun e he => if_neg (mem_compl.mp he)),zero_add] at hu
    refine hu.trans ?_
    rw [repairRank_eq_fee hall]
    obtain ⟨F,hF,hc⟩ := fee_attained (X := X ∪ Pᶜ) (w := fun _ => (1:ℝ)) hall
    rw [hc]
    exact (fee_le hall hF).trans (sum_le_sum fun e _ => by unfold u; split <;> norm_num)
  obtain ⟨F,hF,hc⟩ := fee_attained (X := X) (w := u) hall
  rw [hc]
  simp only [u,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast repair_rank_le hall hF P

/-- Average the bound for independent samples. The choice of the second
discount can use the colors of the two samples. -/
theorem mean_half_credit {U J : Type} [Fintype U] [Fintype J] {p : U → ℝ} {q : J → ℝ}
    (hall : Connected G univ) (hw : ∀ e, 0 ≤ w e)
    (hp : p ∈ stdSimplex ℝ U) (hq : q ∈ stdSimplex ℝ J)
    (x : U → E → Bool) (y : J → E → Bool) (b : U → J → Bool) :
    let R (t : E → Bool) := ∑ a, fee G w (color t a)
    let S (i : U) (j : J) := fee G w ∅ + fee G w (color (x i) (b i j)) -
      ∑ a, fee G w (color (x i) (b i j) ∩ color (y j) a)
    2 * (∑ i, p i * ∑ j, q j * (R (fun e => x i e ^^ y j e) + S i j)) +
        2 * (∑ j, q j * R (y j)) ≤
      2 * fee G w ∅ + (∑ i, p i * R (x i)) +
        ∑ i, p i * ∑ j, q j * ∑ c, ∑ a, fee G w (color (x i) a ∪ color (y j) c) := by
  intro R S
  have hi (i) := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (half_credit hall hw (x i) (y j) (b i j)) (hq.1 j)
  have hsum := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (hp.1 i)
  simpa only [R,S,mul_add,sum_add_distrib,mul_left_comm (q _) (2:ℝ),
    mul_left_comm (p _) (2:ℝ),← mul_sum,← sum_mul,hp.2,hq.2,one_mul] using hsum

#print axioms repair_exchange
#print axioms half_credit
#print axioms fee_paid_set

end
end RailBridge.Paired
