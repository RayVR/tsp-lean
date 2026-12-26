import CouplingCaps
import LevelTrade

/-!
# Joint repair by one resource

A resource can serve a Cartesian product of left and right actions.
Each sample needs either a free match or one resource.
-/

namespace RailBridge.Interface
open Finset
open scoped Matrix
noncomputable section

variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
    {R : I → J → Prop} {A : I → E → Prop} {B : J → E → Prop}
    {W : I → J → E → Prop} {p : I → ℝ} {q : J → ℝ} {cap : E → ℝ}

open Classical

/-- A local pair can use a free match or one compatible resource. -/
def route (R : I → J → Prop) (W : I → J → E → Prop) (x : I × Option E)
    (j : J) : Prop :=
  match x.2 with
  | none => R x.1 j
  | some e => W x.1 j e

/-- In a blocked rectangle each pair needs some resource of U. -/
def Rectangles (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop)
    (A : I → E → Prop) (B : J → E → Prop) (cap : E → ℝ) : Prop :=
  ∀ (S : Finset I) (T : Finset J) (U : Finset E),
    (∀ i ∈ S, ∀ j ∉ T, ¬ R i j) →
    (∀ i ∈ S, ∀ j ∉ T, ∀ e, A i e → B j e → e ∈ U) →
    (∑ i ∈ S, p i) ≤ (∑ j ∈ T, q j) + ∑ e ∈ U, cap e

/-- One joint law can select at most one repair on each outcome. -/
def Routed (p : I → ℝ) (q : J → ℝ) (R : I → J → Prop)
    (W : I → J → E → Prop) (cap : E → ℝ) : Prop :=
  WithinCaps p q Prod.fst id (route R W)
    (fun x _ e => if x.2 = some e then 1 else 0) cap

theorem route_prices :
    Routed p q R W cap ↔
      ∀ (w : E → ℝ) (u : I → ℝ) (v : J → ℝ), (∀ e, 0 ≤ w e) →
        (∀ i j, R i j → u i ≤ v j) →
        (∀ i j e, W i j e → u i ≤ v j + w e) →
        (∑ i, p i * u i) ≤ (∑ j, q j * v j) + ∑ e, cap e * w e := by
  unfold Routed
  rw [withinCaps_iff]
  simp only [pays_iff]
  constructor
  · intro h w u v hw hfree hpaid
    have he := h w hw u (-v) (by
      rintro ⟨i,_|e⟩ j h
      · simpa [dotProduct,← sub_eq_add_neg] using sub_nonpos.mpr (hfree i j h)
      · change W i j e at h
        simpa [dotProduct,ite_mul,← sub_eq_add_neg] using
          (sub_le_iff_le_add'.mpr (hpaid i j e h)))
    simp only [mean,Pi.neg_apply,mul_neg,sum_neg_distrib,dotProduct] at he
    linarith
  intro h w hw u v huv
  have he := h w u (-v) hw (fun i j h => by
    have h' := huv (i,none) j h
    simp [dotProduct] at h'
    simp
    linarith) (fun i j e h => by
      have h' := huv (i,some e) j h
      simp [dotProduct,ite_mul] at h'
      simp
      linarith)
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib] at he
  unfold mean dotProduct
  linarith

theorem Routed.change {U : I → J → E → Prop} (h : Routed p q R W cap)
    (hu : ∀ i j e, W i j e → R i j ∨ U i j e) : Routed p q R U cap := by
  rw [route_prices] at h ⊢
  intro w u v hw hf hp
  refine h w u v hw hf ?_
  intro i j e he
  rcases hu i j e he with h|h
  · exact (hf i j h).trans (le_add_of_nonneg_right (hw e))
  exact hp i j e h

/-- Finite summation by parts for signed levels and a zero total coefficient. -/
private theorem integrate {D : Type} [Fintype D] (w a : D → ℝ) (ha : ∑ i, a i = 0)
    (h : ∀ t, (∑ i ∈ univ.filter (fun i => t < w i), a i) ≤ 0) :
    (∑ i, w i * a i) ≤ 0 := by
  let c := ∑ i, |w i|
  have hc (i) : 0 ≤ w i + c := by
    have hl : |w i| ≤ c := single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)
    linarith [neg_le_abs (w i)]
  have he := (Paired.level_sums hc a (fun t _ => by
    simpa only [sub_lt_iff_lt_add] using h (t - c))).1
  simpa only [add_mul,sum_add_distrib,← mul_sum,ha,mul_zero,add_zero] using he

private theorem integrate_rectangles (he : ∑ i, p i = ∑ j, q j)
    (u : I → ℝ) (v : J → ℝ) (w a : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ t, (∑ i ∈ univ.filter (fun i => t < u i), p i) ≤
      (∑ j ∈ univ.filter (fun j => t < v j), q j) +
      ∑ e ∈ univ.filter (fun e => a e - w e ≤ t ∧ t < a e), cap e) :
    (∑ i, p i * u i) ≤ (∑ j, q j * v j) + ∑ e, cap e * w e := by
  let H : I ⊕ J ⊕ E ⊕ E → ℝ :=
    Sum.elim u (Sum.elim v (Sum.elim a (fun e => a e - w e)))
  let f : I ⊕ J ⊕ E ⊕ E → ℝ :=
    Sum.elim p (Sum.elim (-q) (Sum.elim (-cap) cap))
  have hz : ∑ i, f i = 0 := by
    simp [f,Fintype.sum_sum_type,he,sum_neg_distrib]
  have hlevel (t : ℝ) : (∑ i ∈ univ.filter (fun i => t < H i), f i) ≤ 0 := by
    have ha : (∑ e, if a e - w e ≤ t ∧ t < a e then cap e else 0) =
        (∑ e, if t < a e then cap e else 0) - ∑ e, if t < a e - w e then cap e else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      by_cases h1 : t < a e - w e
      · have h2 : t < a e := by linarith [hw e]
        simp [h1,h2,not_le.mpr h1]
      simp only [le_of_not_gt h1,true_and,if_neg h1,sub_zero]
    have ht := h t
    simp only [sum_filter,ha] at ht
    have hneg (P : Prop) [Decidable P] (x : ℝ) : (if P then -x else 0) = -(if P then x else 0) := by
      split <;> simp
    simp only [sum_filter,H,f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
      hneg, sum_neg_distrib]
    linarith
  have hv := integrate H f hz hlevel
  simp only [H,f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,mul_neg,
    sum_neg_distrib,sub_mul,sum_sub_distrib] at hv
  simp only [mul_comm (p _),mul_comm (q _),mul_comm (cap _)]
  linarith

/-- A compatible law with the edge budgets exists if and only if all blocked rectangles fit. -/
theorem route_iff_rectangles (he : ∑ i, p i = ∑ j, q j) :
    Routed p q R (fun i j e => A i e ∧ B j e) cap ↔ Rectangles p q R A B cap := by
  rw [route_prices]
  constructor
  · intro h S T U hR hc
    have ho := h (fun e => if e ∈ U then 1 else 0) (fun i => if i ∈ S then 1 else 0)
      (fun j => if j ∈ T then 1 else 0) (fun _ => by dsimp only; split <;> norm_num)
      (fun i j hij => by
        dsimp only
        split_ifs with hi hj <;> norm_num
        exact hR i hi j hj hij)
      (fun i j e hit => by
        obtain ⟨hi,hj⟩ := hit
        dsimp only
        by_cases h1 : i ∈ S
        · by_cases h2 : j ∈ T
          · simp [h1,h2]; split <;> norm_num
          simp [h1,h2,hc i h1 j h2 e hi hj]
        rw [if_neg h1]
        split_ifs <;> norm_num)
    simpa [mul_ite,← sum_filter] using ho
  intro h w u v hw hfree hpaid
  let m := -∑ j, |v j|
  let D (e) := insert m ((univ.filter fun i => A i e).image u)
  let a (e) := (D e).max' (insert_nonempty _ _)
  have hl (i e) (hi : A i e) : u i ≤ a e := le_max' (D e) _
    (mem_insert_of_mem (mem_image_of_mem u (mem_filter.mpr ⟨mem_univ i,hi⟩)))
  have hr (j e) (hj : B j e) : a e - w e ≤ v j := by
    rw [sub_le_iff_le_add]
    apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · have hmin : m ≤ v j := (neg_le_neg (single_le_sum (f := fun k => |v k|)
        (fun _ _ => abs_nonneg _) (mem_univ j))).trans (neg_abs_le _)
      exact hmin.trans (le_add_of_nonneg_right (hw _))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hpaid i j e ⟨(mem_filter.mp hi).2,hj⟩
  apply integrate_rectangles he u v w a hw
  intro t
  apply h
  · intro i hi j hj hij
    apply hj
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (hfree i j hij)⟩
  intro i hi j hj e hi' hj'
  have hv : v j ≤ t := le_of_not_gt (fun h => hj (mem_filter.mpr ⟨mem_univ j,h⟩))
  exact mem_filter.mpr ⟨mem_univ _,(hr j e hj').trans hv,
    lt_of_lt_of_le (mem_filter.mp hi).2 (hl i e hi')⟩

#print axioms route_prices
#print axioms route_iff_rectangles

end
end RailBridge.Interface
