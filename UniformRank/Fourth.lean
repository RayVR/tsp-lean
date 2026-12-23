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
    (y : E → ℝ) (hy : R *ᵥ y = y) (S : Finset E) (hc : S.card = 4)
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
      _ = _ := by rw [← sum_filter]; simp [hc]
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
