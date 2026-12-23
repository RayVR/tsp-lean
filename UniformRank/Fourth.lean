import GraphTrace

/-!
# The fourth moment of the edge signs

For two fixed rows, the squared commutator has a diagonal term.
Only four distinct indices on a common cut can reduce this term.
-/

namespace RailBridge.Paired
open Matrix Finset
open scoped Matrix Classical
noncomputable section

variable {E I : Type} [Fintype I] [DecidableEq E] {p : I → ℝ} {d : I → E → ℝ}
    (hp1 : ∑ i, p i = 1) (hd : ∀ t i, d t i * d t i = 1)
    (hp : ∀ a b, a ≠ b → ∑ t, p t * (d t a * d t b) = 0)

omit [DecidableEq E] in
include hd hp in
private theorem pair_diagonal {i j : E} (hij : i ≠ j) (k : E) :
    ∑ t, p t * (d t i * d t j * d t k * d t k) = 0 := by
  simp_rw [mul_assoc (d _ _ * d _ _) (d _ _) (d _ _),hd,mul_one]
  exact hp i j hij

include hp1 hd hp in
private theorem four_sum {i j : E} (hij : i ≠ j) (k l : E) :
    (∑ t, p t * (d t i * d t j * d t k * d t l)) =
      (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
        then ∑ t, p t * (d t i * d t j * d t k * d t l) else 0) +
      (if k = i then if l = j then 1 else 0 else 0) +
      (if k = j then if l = i then 1 else 0 else 0) := by
  have two (u v : E) :
      (∑ t, p t * (d t u * d t v)) = if v = u then 1 else 0 := by
    split
    · subst v; simp_rw [hd,mul_one]; exact hp1
    · exact hp _ _ (Ne.symm ‹_›)
  by_cases hi : k = i
  · subst k
    have h (t : I) : d t i * d t j * d t i * d t l = d t j * d t l := by
      rw [mul_right_comm (d t i),hd,one_mul]
    simp only [h,two,ne_eq,not_true_eq_false,false_and,and_false,ite_false,
      ite_true,hij,zero_add,add_zero]
  by_cases hj : k = j
  · subst k
    have h (t : I) : d t i * d t j * d t j * d t l = d t i * d t l := by
      rw [mul_assoc (d t i),hd,mul_one]
    simp only [h,two,ne_eq,not_true_eq_false,false_and,and_false,ite_false,
      ite_true,hi,zero_add,add_zero]
  by_cases ha : l = i
  · subst l
    have h (t : I) : d t i * d t j * d t k * d t i = d t j * d t k := by
      rw [mul_right_comm _ (d t k),mul_right_comm (d t i),hd,one_mul]
    simp [h,two,hi,hj]
  by_cases hb : l = j
  · subst l
    have h (t : I) : d t i * d t j * d t k * d t j = d t i * d t k := by
      rw [mul_right_comm _ (d t k),mul_assoc (d t i),hd,mul_one]
    simp [h,two,hi,hj]
  by_cases he : k = l
  · subst l
    simp [pair_diagonal hd hp hij,hi,hj]
  · simp [hij,hi,hj,ha,hb,he,Ne.symm hi,Ne.symm hj,Ne.symm ha,Ne.symm hb]

include hp1 hd hp in
private theorem sign_entry {i j : E} (hij : i ≠ j) (r : E → ℝ) (k l : E) :
    (∑ t, p t * ((r k * d t k * (d t j - d t i)) * (r l * d t l * (d t j - d t i)))) =
      (if l = k then 2 * r k ^ 2 else 0) -
        (if k = i then if l = j then 2 * r i * r j else 0 else 0) -
        (if k = j then if l = i then 2 * r i * r j else 0 else 0) -
        2 * (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
          then r k * r l * (∑ t, p t * (d t i * d t j * d t k * d t l)) else 0) := by
  have two : (∑ t, p t * (d t k * d t l)) = if l = k then 1 else 0 := by
    split
    · subst l; simp_rw [hd,mul_one]; exact hp1
    · exact hp _ _ (Ne.symm ‹_›)
  have f (t : I) :
      p t * ((r k * d t k * (d t j - d t i)) * (r l * d t l * (d t j - d t i))) =
        2 * r k * r l *
          (p t * (d t k * d t l) - p t * (d t i * d t j * d t k * d t l)) := by
    linear_combination p t * r k * r l * d t k * d t l * hd t j +
      p t * r k * r l * d t k * d t l * hd t i
  simp only [f,← mul_sum,sum_sub_distrib,two]
  conv_lhs => rw [four_sum hp1 hd hp hij]
  have g : (if l = k then 2 * r k ^ 2 else 0) =
      2 * r k * r l * (if l = k then 1 else 0) := by
    split <;> [subst l; skip] <;> ring
  have h (a b : E) (hab : r i * r j = r a * r b) :
      (if k = a then if l = b then 2 * r i * r j else 0 else 0) =
      2 * r k * r l * (if k = a then if l = b then 1 else 0 else 0) := by
    split_ifs with hk hl
    · rw [hk,hl, mul_one, mul_assoc,hab,mul_assoc]
    all_goals ring
  rw [g,h i j rfl,h j i (mul_comm _ _)]
  have hite (b : Prop) [Decidable b] (x : ℝ) :
      (if b then r k * r l * x else 0) = r k * r l * (if b then x else 0) := by
    split <;> ring
  rw [hite]
  ring

variable [Fintype E]

include hd hp hp1 in
private theorem entry_sum {i j : E} (hij : i ≠ j) (r : E → ℝ) :
    (∑ k, if k ≠ i ∧ k ≠ j then r k ^ 2 else 0) * 2 ≤
      (∑ t, p t * (∑ k, r k * d t k * (d t j - d t i)) ^ 2) +
        2 * (∑ k, ∑ l, if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
        then r k * r l * (∑ t, p t * (d t i * d t j * d t k * d t l)) else 0) := by
  have hsum (k : E) : (if k ≠ i ∧ k ≠ j then r k ^ 2 else 0) =
      r k ^ 2 - (if k = i then r i ^ 2 else 0) - (if k = j then r j ^ 2 else 0) := by
    by_cases hi : k = i
    · subst k; simp [hij]
    by_cases hj : k = j
    · subst k; simp [hi]
    simp [hi,hj]
  have hdiag (k : E) (a b : E) :
      (∑ l : E, if k = a then if l = b then 2 * r i * r j else 0 else 0) =
      if k = a then 2 * r i * r j else 0 := by by_cases h : k = a <;> simp [h]
  simp only [hsum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  conv_rhs =>
    lhs
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    enter [2,k]
    rw [sum_comm]
  conv_rhs =>
    lhs
    rw [sum_comm]
    simp only [sign_entry hp1 hd hp hij r,sum_sub_distrib,hdiag,sum_ite_eq',mem_univ,ite_true,
      ← mul_sum]
  linarith [sq_nonneg (r i - r j)]

variable {V : Type} {S : V → Finset E} {U : Finset V}

/-- Move the four-edge terms to the vertices whose stars give the cuts. -/
private theorem on_stars (R : Matrix E E ℝ)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (∑ t, p t * (d t i * d t j * d t k * d t l)) =
        ∑ v ∈ U, if i ∈ S v ∧ j ∈ S v ∧ k ∈ S v ∧ l ∈ S v then (1 : ℝ) else 0) :
    (∑ i, ∑ j, ∑ k, ∑ l, if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
      then R i k * R k j * (R i l * R l j) *
        (∑ t, p t * (d t i * d t j * d t k * d t l)) else 0) =
    (∑ v ∈ U, ∑ i ∈ S v, ∑ j ∈ S v, ∑ k ∈ S v, ∑ l ∈ S v,
      if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
      then R i k * R k j * (R i l * R l j) else 0) := by
  have hs (v : V) : S v = univ.filter (· ∈ S v) := by ext; simp
  conv_rhs =>
    enter [2,v]
    rw [hs v]
    simp only [sum_filter,ite_sum_zero]
  conv_rhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
    enter [2,j]
    rw [sum_comm]
    enter [2,k]
    rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
  · rw [if_pos h,h4 i j k l h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
      mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [if_pos h,mul_ite,mul_one,mul_zero,ite_and]
  · simp only [if_neg h,ite_self,sum_const_zero]

/-- A row of a symmetric involution has squared norm one. -/
theorem reflection_row (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1) (k : E) :
    ∑ i, R k i ^ 2 = 1 := by
  have ht (i : E) : R i k = R k i :=
    congrArg (fun a : Matrix E E ℝ => a k i) hs
  simpa only [mul_apply, ht, ← sq, one_apply_eq] using
    congrArg (fun a : Matrix E E ℝ => a k k) hr

theorem reflection_entry (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1) (k i : E) :
    R k i ^ 2 ≤ 1 := by
  exact (single_le_sum (f := fun j => R k j ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans_eq (reflection_row R hs hr k)

private theorem cross_lower (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1) :
    (∑ k, ∑ i, if k ≠ i then R k i ^ 2 * (1 - R k i ^ 2) else 0) -
      (∑ k, |R k k|) ≤
      ∑ i, ∑ j, ∑ k, if i ≠ j ∧ k ≠ i ∧ k ≠ j then (R i k * R k j) ^ 2 else 0 := by
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  have hk := reflection_row R hs hr k
  have hd : R k k ^ 2 ≤ |R k k| := by
    nlinarith [sq_abs (R k k), sq_nonneg (|R k k| - 1 / 2),
      abs_nonneg (R k k),reflection_entry R hs hr k k]
  have hh : (∑ i, R k i ^ 2 * R k k ^ 2) ≤ |R k k| := by
    rw [← sum_mul,hk,one_mul]; exact hd
  refine (sub_le_sub_left hh _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : k = i
  · subst i
    simp only [ne_eq,not_true_eq_false,false_and,and_false,ite_false,sum_const_zero]
    exact sub_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have ht : R i k = R k i :=
    congrArg (fun a : Matrix E E ℝ => a k i) hs
  have he (j) :
      (if i ≠ j ∧ k ≠ i ∧ k ≠ j then (R i k * R k j) ^ 2 else 0) =
      R k i ^ 2 * R k j ^ 2 - (if j = i then R k i ^ 2 * R k i ^ 2 else 0) -
        (if j = k then R k i ^ 2 * R k k ^ 2 else 0) := by
    by_cases hi : j = i
    · subst j; simp [Ne.symm h]
    by_cases hj : j = k
    · subst j; simp [h]
    simp [h,hi,hj,Ne.symm hi,Ne.symm hj,ht,mul_pow]
  simp only [he,if_pos h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,hk]
  exact le_of_eq (by ring)

include hd hp hp1 in
/-- Except for the diagonal and the stars, the mean square of the commutator
controls the spread of the squared entries of each row. -/
theorem sign_fourth (R : Matrix E E ℝ) (hs : Rᵀ = R) (hr : R * R = 1)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (∑ t, p t * (d t i * d t j * d t k * d t l)) =
        ∑ v ∈ U, if i ∈ S v ∧ j ∈ S v ∧ k ∈ S v ∧ l ∈ S v then (1 : ℝ) else 0) :
    2 * ((∑ k, ∑ i, if k ≠ i then R k i ^ 2 * (1 - R k i ^ 2) else 0) -
      (∑ k, |R k k|)) ≤
      (∑ t, p t * ∑ i, ∑ j,
        (∑ k, R i k * R k j * d t k * (d t j - d t i)) ^ 2) +
      2 * (∑ v ∈ U, ∑ i ∈ S v, ∑ j ∈ S v, ∑ k ∈ S v, ∑ l ∈ S v,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
        then R i k * R k j * (R i l * R l j) else 0) := by
  rw [← on_stars R h4]
  refine (mul_le_mul_of_nonneg_left (cross_lower R hs hr) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  conv_rhs =>
    lhs
    simp only [mul_sum]
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  rw [mul_sum,mul_sum (a := (2:ℝ)),← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum (a := (2:ℝ)),← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j; simp
  · conv_lhs =>
      rw [mul_comm]
      simp only [ne_eq,hij,not_false_eq_true,true_and]
    exact entry_sum hp1 hd hp hij (fun k => R i k * R k j)

#print axioms sign_fourth

end
end RailBridge.Paired

/-!
# Rows of a reflection with a large entry

The off-diagonal terms of each row have squared sum at most one.
Unless one entry takes most of that sum, the fourth moment has a strict loss.
-/

namespace RailBridge.Paired
open Matrix Finset
open scoped Matrix Classical
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq E] {R : Matrix E E ℝ}
    (hs : Rᵀ = R) (hr : R * R = 1)

include hs hr in
theorem weak_row_count :
    ((univ.filter fun i => ¬ ∃ j, i ≠ j ∧ 15 / 16 < R i j ^ 2).card : ℝ) ≤
      16 * (∑ i, ∑ j, if i ≠ j then R i j ^ 2 * (1 - R i j ^ 2) else 0) +
        ∑ i, |R i i| := by
  rw [card_filter]
  push_cast
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := reflection_row R hs hr i
  rw [mul_sum]
  split
  next hn =>
    push_neg at hn
    conv_lhs => rw [← ht]
    have ha : |R i i| = ∑ j, if j = i then |R i j| else 0 := by simp
    rw [ha,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · subst j; simp only [ne_eq,not_true_eq_false,ite_false,ite_true,mul_zero,zero_add]
      nlinarith [sq_abs (R i i),abs_nonneg (R i i),reflection_entry R hs hr i i]
    rw [if_pos h,if_neg (Ne.symm h)]
    nlinarith [mul_nonneg (sq_nonneg (R i j)) (sub_nonneg.mpr (hn j h))]
  next =>
    refine add_nonneg (sum_nonneg fun j _ => mul_nonneg (by norm_num) ?_) (abs_nonneg _)
    split
    · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (reflection_entry R hs hr i j))
    · exact le_rfl

variable {S : V → Finset E} {U : Finset V}

theorem star_diagonal_price (hcount : ∀ e, (U.filter fun v => e ∈ S v).card ≤ 2)
    (R : Matrix E E ℝ) :
    (∑ v ∈ U, ∑ i ∈ S v, |R i i|) ≤ 2 * ∑ i, |R i i| := by
  have h (v : V) : S v = univ.filter (· ∈ S v) := by ext; simp
  conv_lhs => enter [2,v]; rw [h v,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount i) (abs_nonneg _)

include hs hr in
theorem star_pair_price (hpair : ∀ i j, i ≠ j →
    (U.filter fun v => i ∈ S v ∧ j ∈ S v).card ≤ 1) :
    (∑ v ∈ U, ∑ i ∈ S v, ∑ k ∈ S v, if i ≠ k then
      R i k ^ 2 * (1 - R i k ^ 2) else 0) ≤
      (∑ i, ∑ k, if i ≠ k then R i k ^ 2 * (1 - R i k ^ 2) else 0) := by
  have h (v : V) : S v = univ.filter (· ∈ S v) := by ext; simp
  conv_lhs =>
    enter [2,v]
    rw [h v]
    simp only [sum_filter,ite_sum_zero]
  conv_lhs =>
    rw [sum_comm]
    enter [2,i]; rw [sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst i; simp
  simp only [if_pos (show i ≠ j from hij),← ite_and]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_of_le_one_left ?_ (by exact_mod_cast hpair i j hij)
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (reflection_entry R hs hr i j))

include hs hr in
/-- A large entry gives a bound on the corresponding coordinate of a fixed vector. -/
theorem strong_coordinate {i j : E} (hij : 15 / 16 < R i j ^ 2)
    (y : E → ℝ) (hy : R *ᵥ y = y) (S : Finset E) (hc : S.card ≤ 4)
    {t : ℝ} (ht : 0 < t) (hty : ∀ k, |y k| ≤ if k ∈ S then t else 0) :
    |y i| < |y j| + t / 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase j) (R i) y
  have hx : (∑ k ∈ univ.erase j, R i k ^ 2) < 1 / 16 := by
    have := add_sum_erase univ (fun k => R i k ^ 2) (mem_univ j)
    rw [reflection_row R hs hr] at this
    dsimp only at this
    linarith only [this,hij]
  have hy2 : (∑ k ∈ univ.erase j, y k ^ 2) ≤ 4 * t ^ 2 := by
    calc
      _ ≤ ∑ k, y k ^ 2 := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ k, if k ∈ S then t ^ 2 else 0 := by
        refine sum_le_sum fun k _ => ?_
        have he := hty k
        rw [← sq_abs]
        split at he <;> simp only [*, ite_true, ite_false] <;>
          nlinarith [abs_nonneg (y k)]
      _ ≤ _ := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
  have hh : (∑ k ∈ univ.erase j, R i k * y k) ^ 2 < (t / 2) ^ 2 := by
    refine h.trans_lt ?_
    have ht' := mul_le_mul_of_nonneg_left hy2
      (sum_nonneg (s := univ.erase j) fun k _ => sq_nonneg (R i k))
    refine ht'.trans_lt ?_
    nlinarith [mul_lt_mul_of_pos_right hx (show 0 < 4 * t ^ 2 by positivity)]
  have hv : (∑ k, R i k * y k) = y i := congrFun hy i
  rw [sum_erase_eq_sub (mem_univ j),hv] at hh
  have ha : |y i - R i j * y j| < t / 2 := by
    nlinarith [sq_abs (y i - R i j * y j)]
  have ha' : |R i j| ≤ 1 := by
    nlinarith [sq_abs (R i j),reflection_entry R hs hr i j]
  have hb := add_lt_add_of_lt_of_le ha <|
    show |R i j * y j| ≤ |y j| by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha'
  linarith [abs_sub_abs_le_abs_sub (y i) (R i j * y j)]

end
end RailBridge.Paired

/-!
# Comparison of two finite sign laws

Pair orthogonality and the fourth-moment classes compare every signed slice.
-/

namespace RailBridge.Paired
open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {p q : I → ℝ} {d : I → E → ℝ}

private theorem sign_ne_neg {u v : ℝ} (hu : u * u = 1) (hv : v * v = 1)
    (hne : u ≠ v) : v = -u := by
  have hz : (u - v) * (u + v) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact (hne (sub_eq_zero.mp h)).elim
  · linarith

omit [DecidableEq E] in
private theorem weighted_square
    (hr1 : ∑ t, p t = 1) (hr2 : ∀ x y, x ≠ y → ∑ t, p t * (d t x * d t y) = 0)
    (hd : ∀ t x, d t x * d t x = 1) (c : E → ℝ) :
    ∑ t, p t * (∑ k, c k * d t k) ^ 2 = ∑ k, c k ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm, sum_eq_single k]
  ·
    rw [show ∑ t, p t * (c k * d t k * (c k * d t k)) =
        c k ^ 2 * ∑ t, p t * (d t k * d t k) by
          simp only [Finset.mul_sum]
          apply sum_congr rfl
          intro t _
          ring]
    simp_rw [hd, mul_one]
    rw [hr1]
    ring
  · intro l _ hlk
    rw [show ∑ t, p t * ((c k * d t k) * (c l * d t l)) =
        c k * c l * ∑ t, p t * (d t k * d t l) by
          simp only [Finset.mul_sum]
          apply sum_congr rfl
          intro t _
          ring,
      hr2 k l (Ne.symm hlk)]
    ring
  · simp

/-- Two orthogonal sign laws differ by at most a factor of two on each slice. -/
theorem slice_square
    (hp1 : ∑ t, p t = 1)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∑ t, q t = 1)
    (hd : ∀ t i, d t i * d t i = 1)
    (hp2 : ∀ a b, a ≠ b → ∑ t, p t * (d t a * d t b) = 0)
    (hq2 : ∀ a b, a ≠ b → ∑ t, q t * (d t a * d t b) = 0)
    (h4 : ∀ i j k l,
      (∀ t, d t i * d t j * d t k * d t l = 1) ∨
        ∑ t, p t * (d t i * d t j * d t k * d t l) = 0)
    (i j : E) (a : E → ℝ) :
    (∑ t, q t * (∑ k, a k * d t k * (d t j - d t i)) ^ 2) ≤
      2 * (∑ t, p t * (∑ k, a k * d t k * (d t j - d t i)) ^ 2) := by
  by_cases hij : i = j
  · subst j
    simp
  let R (k l : E) : Prop := ∀ t, d t i * d t j * d t k * d t l = 1
  have hRij : R i j := by
    intro t
    rw [show d t i * d t j * d t i * d t j =
      (d t i * d t i) * (d t j * d t j) by ring, hd, hd]
    norm_num
  have hRsymm {k l : E} (h : R k l) : R l k := by
    intro t
    rw [show d t i * d t j * d t l * d t k = d t i * d t j * d t k * d t l by ring]
    exact h t
  have hRuniq {k l m : E} (hkl : R k l) (hkm : R k m) : l = m := by
    by_contra hlm
    have heach (t : I) : d t l * d t m = 1 := by
      calc
        d t l * d t m = (d t i * d t i) * (d t j * d t j) *
            (d t k * d t k) * (d t l * d t m) := by rw [hd, hd, hd]; ring
        _ =
            (d t i * d t j * d t k * d t l) *
              (d t i * d t j * d t k * d t m) := by ring
        _ = 1 := by rw [hkl t, hkm t]; norm_num
    have hone : ∑ t, p t * (d t l * d t m) = 1 := by
      simp_rw [heach, mul_one]
      exact hp1
    rw [hp2 l m hlm] at hone
    norm_num at hone
  let H (k : E) : Prop := ∃ l, R k l
  let s (k : E) : E := if hk : H k then Classical.choose hk else k
  have hsR {k : E} (hk : H k) : R k (s k) := by
    simp only [s, dif_pos hk]
    exact Classical.choose_spec hk
  have hsH {k : E} (hk : H k) : H (s k) := ⟨k, hRsymm (hsR hk)⟩
  have hs_involutive : Function.Involutive s := by
    intro k
    by_cases hk : H k
    · exact hRuniq (hsR (hsH hk)) (hRsymm (hsR hk))
    · simp [s, hk]
  have hs_ne {k : E} (hk : H k) : s k ≠ k := by
    intro hsk
    have hRkk : R k k := by simpa [hsk] using hsR hk
    have heach (t : I) : d t i * d t j = 1 := by
      have ht := hRkk t
      rw [show d t i * d t j * d t k * d t k =
        d t i * d t j * (d t k * d t k) by ring, hd, mul_one] at ht
      exact ht
    have hone : ∑ t, p t * (d t i * d t j) = 1 := by
      simp_rw [heach, mul_one]
      exact hp1
    rw [hp2 i j hij] at hone
    norm_num at hone
  let c (k : E) : ℝ := if hk : H k then (a k - a (s k)) / 2 else a k
  have hc_partner {k : E} (hk : H k) : c (s k) = -c k := by
    have hsk := hsH hk
    simp only [c, dif_pos hk, dif_pos hsk]
    rw [hs_involutive k]
    ring
  let b (k : E) : ℝ := a k - c k
  have hb_zero {k : E} (hk : ¬ H k) : b k = 0 := by simp [b, c, hk]
  have hb_partner {k : E} (hk : H k) : b (s k) = b k := by
    have hsk := hsH hk
    simp only [b, c, dif_pos hk, dif_pos hsk]
    rw [hs_involutive k]
    ring
  have hslice (t : I) :
      ∑ k, a k * d t k * (d t j - d t i) =
        (d t j - d t i) * ∑ k, c k * d t k := by
    by_cases ht : d t i = d t j
    · simp [ht]
    have hji : d t j = -d t i := sign_ne_neg (hd t i) (hd t j) ht
    have hsneg {k : E} (hk : H k) : d t (s k) = -d t k := by
      have hr := hsR hk t
      rw [hji] at hr
      have hprod : d t k * d t (s k) = -1 := by
        nlinarith [hd t i]
      calc
        d t (s k) = (d t k * d t k) * d t (s k) := by rw [hd]; norm_num
        _ = d t k * (d t k * d t (s k)) := by ring
        _ = -d t k := by rw [hprod]; ring
    have hbsum : ∑ k, b k * d t k = 0 := by
      have hperm := Equiv.sum_comp hs_involutive.toPerm (fun k => b k * d t k)
      have hperm' : ∑ k, b (s k) * d t (s k) = ∑ k, b k * d t k := by
        simpa using hperm
      have hneg : ∑ k, b (s k) * d t (s k) = -∑ k, b k * d t k := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro k _
        by_cases hk : H k
        · rw [hb_partner hk, hsneg hk]
          ring
        · rw [hb_zero hk]
          have hsk : s k = k := by simp [s, hk]
          rw [hsk, hb_zero hk]
          ring
      rw [hneg] at hperm'
      linarith
    calc
      ∑ k, a k * d t k * (d t j - d t i) =
          (d t j - d t i) * ∑ k, a k * d t k := by
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro k _
            ring
      _ = (d t j - d t i) * ∑ k, (c k + b k) * d t k := by
            apply congrArg ((d t j - d t i) * ·)
            apply sum_congr rfl
            intro k _
            simp only [b]
            ring
      _ = _ := by
        have he : ∑ k, (c k + b k) * d t k =
            (∑ k, c k * d t k) + ∑ k, b k * d t k := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro k _
          ring
        rw [he, hbsum, add_zero]
  have hqnorm : ∑ t, q t * (∑ k, c k * d t k) ^ 2 = ∑ k, c k ^ 2 :=
    weighted_square hq1 hq2 hd c
  have hpnorm : ∑ t, p t * (∑ k, c k * d t k) ^ 2 = ∑ k, c k ^ 2 :=
    weighted_square hp1 hp2 hd c
  have hdiff (t : I) : (d t j - d t i) ^ 2 ≤ 4 := by
    nlinarith [hd t i, hd t j, sq_nonneg (d t i + d t j)]
  have hqbound :
      (∑ t, q t * (∑ k, a k * d t k * (d t j - d t i)) ^ 2) ≤
        4 * ∑ k, c k ^ 2 := by
    calc
      _ ≤ ∑ t, q t * (4 * (∑ k, c k * d t k) ^ 2) := by
        apply sum_le_sum
        intro t _
        rw [hslice t]
        apply mul_le_mul_of_nonneg_left _ (hq0 t)
        nlinarith [mul_nonneg (sub_nonneg.mpr (hdiff t))
          (sq_nonneg (∑ k, c k * d t k))]
      _ = 4 * ∑ k, c k ^ 2 := by
        rw [← hqnorm, mul_comm, Finset.sum_mul]
        apply sum_congr rfl
        intro t _
        ring
  have hmoment (k l : E) :
      (∑ t, p t * (d t i * d t j * d t k * d t l)) = if R k l then 1 else 0 := by
    split
    next hR =>
      calc
        _ = ∑ t, p t := by
          apply sum_congr rfl
          intro t _
          rw [hR t]
          ring
        _ = 1 := hp1
    next hnR =>
      rcases h4 i j k l with hR | hz
      · exact (hnR hR).elim
      · exact hz
  have hfour :
      ∑ k, ∑ l, c k * c l *
        (∑ t, p t * (d t i * d t j * d t k * d t l)) ≤ 0 := by
    apply sum_nonpos
    intro k _
    apply sum_nonpos
    intro l _
    rw [hmoment]
    split
    next hR =>
      have hk : H k := ⟨l, hR⟩
      have hsl : s k = l := hRuniq (hsR hk) hR
      rw [← hsl, hc_partner hk]
      nlinarith [sq_nonneg (c k)]
    next => simp
  have hcross (t : I) :
      (∑ k, ∑ l, c k * c l *
          (p t * (d t i * d t j * d t k * d t l))) =
        p t * (d t i * d t j) * (∑ k, c k * d t k) ^ 2 := by
    simp only [sq, Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  have hpoint (t : I) :
      p t * (∑ k, a k * d t k * (d t j - d t i)) ^ 2 =
        2 * (p t * (∑ k, c k * d t k) ^ 2) -
          2 * (∑ k, ∑ l, c k * c l *
            (p t * (d t i * d t j * d t k * d t l))) := by
    rw [hslice t, hcross t]
    have he : (d t j - d t i) ^ 2 = 2 - 2 * (d t i * d t j) := by
      nlinarith [hd t i, hd t j]
    rw [mul_pow, he]
    ring
  have hcross_sum :
      (∑ t, ∑ k, ∑ l, c k * c l *
          (p t * (d t i * d t j * d t k * d t l))) =
        ∑ k, ∑ l, c k * c l *
          (∑ t, p t * (d t i * d t j * d t k * d t l)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
  have hpbound : 2 * ∑ k, c k ^ 2 ≤
      ∑ t, p t * (∑ k, a k * d t k * (d t j - d t i)) ^ 2 := by
    rw [sum_congr rfl fun t _ => hpoint t, sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hcross_sum, hpnorm]
    linarith
  linarith

#print axioms slice_square

end
end RailBridge.Paired
