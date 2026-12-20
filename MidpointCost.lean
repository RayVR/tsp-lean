import RealTourExchange

/-!
# Midpoint cost and turn fee

Each slot has two ends in `W`.
The function `halfLink` gives half the cost of the slot edge.
The function `middleDist` gives the distance between the midpoints of two slots.
The function `turnFee` gives the net cost to connect two ends.
-/

namespace FundamentalMatch
open Finset

variable {A W : Type} [DecidableEq A]
    (v : A → Bool → W) (c : W → W → ℝ)

omit [DecidableEq A] in
noncomputable def halfLink (a : A) : ℝ := c (v a false) (v a true) / 2

noncomputable def middleDist (a b : A) : ℝ :=
  if a = b then 0 else
    halfLink v c a + halfLink v c b +
      min (min (c (v a false) (v b false)) (c (v a false) (v b true)))
        (min (c (v a true) (v b false)) (c (v a true) (v b true)))

omit [DecidableEq A] in
noncomputable def turnFee (a b : A) (i j : Bool) : ℝ :=
  min (c (v a i) (v b j))
    (min (c (v a (!i)) (v b j) - 2 * halfLink v c a)
         (c (v a i) (v b (!j)) - 2 * halfLink v c b))

omit [DecidableEq A] in
private lemma min4_le (a b : A) (i j : Bool) :
    min (min (c (v a false) (v b false)) (c (v a false) (v b true)))
      (min (c (v a true) (v b false)) (c (v a true) (v b true))) ≤ c (v a i) (v b j) := by
  cases i <;> cases j
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

omit [DecidableEq A] in
private lemma exists_min4 (a b : A) :
    ∃ p q : Bool,
      min (min (c (v a false) (v b false)) (c (v a false) (v b true)))
        (min (c (v a true) (v b false)) (c (v a true) (v b true))) = c (v a p) (v b q) := by
  rcases min_choice (min (c (v a false) (v b false)) (c (v a false) (v b true)))
      (min (c (v a true) (v b false)) (c (v a true) (v b true))) with h | h <;> rw [h]
  · rcases min_choice (c (v a false) (v b false)) (c (v a false) (v b true)) with h' | h'
    · exact ⟨false, false, h'⟩
    · exact ⟨false, true, h'⟩
  · rcases min_choice (c (v a true) (v b false)) (c (v a true) (v b true)) with h' | h'
    · exact ⟨true, false, h'⟩
    · exact ⟨true, true, h'⟩

private lemma sum_bool_reindex (p : Bool) (f : Bool → ℝ) :
    (∑ i : Bool, f i) = f p + f (!p) := by
  let e : Bool ≃ Bool :=
    ⟨fun i => xor i p, fun i => xor i p,
      fun i => by cases i <;> cases p <;> rfl,
      fun i => by cases i <;> cases p <;> rfl⟩
  rw [← Fintype.sum_equiv e (fun i => f (e i)) f (fun _ => rfl)]
  simp [e, Fintype.sum_bool, add_comm]

variable (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z)

section
include cs

omit [DecidableEq A] in
private lemma cost_opp (a : A) (p : Bool) :
    c (v a p) (v a (!p)) = 2 * halfLink v c a := by
  cases p <;> simp only [Bool.not_false, Bool.not_true, halfLink]
  · ring
  · rw [cs]; ring

/-- The midpoint distance is symmetric. -/
theorem middle_symm (a b : A) : middleDist v c a b = middleDist v c b a := by
  unfold middleDist
  by_cases h : a = b
  · simp [h]
  · have h' : b ≠ a := Ne.symm h
    simp only [if_neg h, if_neg h']
    rw [add_comm (halfLink v c a), cs (v a false) (v b false), cs (v a false) (v b true),
      cs (v a true) (v b false), cs (v a true) (v b true), min_min_min_comm]

end

/-- The midpoint distance from a slot to itself is zero. -/
theorem middle_zero (a : A) : middleDist v c a a = 0 := by
  simp [middleDist]

section
include cs cz ct

omit [DecidableEq A] in
private lemma cost_nonneg (x y : W) : 0 ≤ c x y := by
  linarith [cz x, cs x y, ct x y x]

omit [DecidableEq A] in
private lemma cost_same_slot (a : A) (j k : Bool) :
    c (v a j) (v a k) ≤ 2 * halfLink v c a := by
  cases j <;> cases k <;> unfold halfLink
  · rw [cz]; linarith [cost_nonneg c cs cz ct (v a false) (v a true)]
  · linarith
  · linarith [cs (v a true) (v a false)]
  · rw [cz]; linarith [cost_nonneg c cs cz ct (v a false) (v a true)]

/-- Each pair of ends gives an upper bound on the midpoint distance. -/
theorem middle_upper (a b : A) (i j : Bool) :
    middleDist v c a b ≤ halfLink v c a + halfLink v c b + c (v a i) (v b j) := by
  unfold middleDist
  split_ifs
  · have h1 := cost_nonneg c cs cz ct (v a false) (v a true)
    have h2 := cost_nonneg c cs cz ct (v b false) (v b true)
    have h3 := cost_nonneg c cs cz ct (v a i) (v b j)
    unfold halfLink
    linarith
  · linarith [min4_le v c a b i j]

/-- The midpoint distance obeys the triangle inequality. -/
theorem middle_triangle (a b d : A) :
    middleDist v c a d ≤ middleDist v c a b + middleDist v c b d := by
  by_cases hab : a = b
  · rw [hab, middle_zero, zero_add]
  by_cases hbd : b = d
  · rw [hbd, middle_zero, add_zero]
  obtain ⟨i, j, hij⟩ := exists_min4 v c a b
  obtain ⟨k, l, hkl⟩ := exists_min4 v c b d
  have h1 : middleDist v c a b = halfLink v c a + halfLink v c b + c (v a i) (v b j) := by
    simp only [middleDist, if_neg hab, hij]
  have h2 : middleDist v c b d = halfLink v c b + halfLink v c d + c (v b k) (v d l) := by
    simp only [middleDist, if_neg hbd, hkl]
  have hu := middle_upper v c cs cz ct a d i l
  have hmid := cost_same_slot v c cs cz ct b j k
  linarith [ct (v a i) (v b j) (v d l), ct (v b j) (v b k) (v d l)]

end

section
include cs ct

/-- The sum of the four turn fees has a bound from the midpoint distance. -/
theorem turnFee_mean (a b : A) (hne : a ≠ b) :
    (∑ i, ∑ j, turnFee v c a b i j) ≤
       4 * middleDist v c a b - 6 * (halfLink v c a + halfLink v c b) := by
  obtain ⟨p, q, hpq⟩ := exists_min4 v c a b
  have hmd : middleDist v c a b = halfLink v c a + halfLink v c b + c (v a p) (v b q) := by
    simp only [middleDist, if_neg hne, hpq]
  rw [sum_bool_reindex p, sum_bool_reindex q, sum_bool_reindex q]
  have h00 : turnFee v c a b p q ≤ c (v a p) (v b q) :=
    min_le_left _ _
  have h10 : turnFee v c a b (!p) q ≤ c (v a p) (v b q) - 2 * halfLink v c a := by
    unfold turnFee
    simp only [Bool.not_not]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h01 : turnFee v c a b p (!q) ≤ c (v a p) (v b q) - 2 * halfLink v c b := by
    unfold turnFee
    simp only [Bool.not_not]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have h11a : turnFee v c a b (!p) (!q) ≤ c (v a p) (v b (!q)) - 2 * halfLink v c a := by
    unfold turnFee
    simp only [Bool.not_not]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h11b : turnFee v c a b (!p) (!q) ≤ c (v a (!p)) (v b q) - 2 * halfLink v c b := by
    unfold turnFee
    simp only [Bool.not_not]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have ha : c (v a (!p)) (v a p) = 2 * halfLink v c a := by
    rw [cs]
    exact cost_opp v c cs a p
  have hb : c (v b q) (v b (!q)) = 2 * halfLink v c b :=
    cost_opp v c cs b q
  have ht1 := ct (v a p) (v b q) (v b (!q))
  have ht2 := ct (v a (!p)) (v a p) (v b q)
  linarith

end

#print axioms middle_symm
#print axioms middle_zero
#print axioms middle_triangle
#print axioms middle_upper
#print axioms turnFee_mean

end FundamentalMatch
