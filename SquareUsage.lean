import SquareBits

/-!
# Usage of the square choices

The eight choices give fixed total usage at each matched or unmatched port.
-/

namespace RailBridge

open Finset

private theorem xor_eq_iff_ne_eqb (x s r : Bool) :
    (x ^^ s) = r ↔ x ≠ (s == r) := by
  cases x <;> cases s <;> cases r <;> decide

private theorem not_xor_eq_iff_eq_eqb (x s r : Bool) :
    (¬(x ^^ s) = r) ↔ x = (s == r) := by
  cases x <;> cases s <;> cases r <;> decide

private theorem unmatched_sign_sum (x r A K : Bool) (a b : ℝ) :
    (∑ s : Bool,
      ((if x ^^ s == r then a else 0) +
      (if x ^^ s then b else 0) +
      2 * (if A && !(x ^^ s == r) && K then a else 0))) =
        a + b + 2 * (if A && K then a else 0) := by
  rw [Fintype.sum_bool]
  cases x <;> cases r <;> cases A <;> cases K <;> norm_num <;> ring

private theorem unmatched_usage_bits (x : Bool → Bool) (u r l : Bool)
    (a b : ℝ) :
    (∑ d : Bool, ∑ s : Bool, ∑ k : Bool,
      ((if x d ^^ s == r then a else 0) +
      (if x d ^^ s then b else 0) +
      2 * (if !(u ^^ d) && !(x d ^^ s == r) && (l != k) then a else 0))) =
        6 * a + 4 * b := by
  calc
    _ = ∑ d : Bool, ∑ k : Bool,
        (a + b + 2 * (if !(u ^^ d) && (l != k) then a else 0)) := by
      apply Fintype.sum_congr
      intro d
      rw [sum_comm]
      apply Fintype.sum_congr
      intro k
      exact unmatched_sign_sum (x d) r (!(u ^^ d)) (l != k) a b
    _ = 6 * a + 4 * b := by
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      cases u <;> cases l <;> norm_num <;> ring

private theorem matched_sign_sum (x r A : Bool) (a b : ℝ) :
    (∑ s : Bool, (b + 2 * (if A && !(x ^^ s == r) then a else 0))) =
      2 * b + 2 * (if A then a else 0) := by
  rw [Fintype.sum_bool]
  cases x <;> cases r <;> cases A <;> norm_num <;> ring

private theorem matched_usage_bits (x : Bool → Bool → Bool)
    (r : Bool → Bool) (u : Bool) (a b : ℝ) :
    (∑ d : Bool, ∑ s : Bool, ∑ k : Bool,
      (b + 2 * (if (u ^^ d) && !(x d k ^^ s == r k) then a else 0))) =
        4 * a + 8 * b := by
  calc
    _ = ∑ d : Bool, ∑ k : Bool,
        (2 * b + 2 * (if u ^^ d then a else 0)) := by
      apply Fintype.sum_congr
      intro d
      rw [sum_comm]
      apply Fintype.sum_congr
      intro k
      exact matched_sign_sum (x d k) (r k) (u ^^ d) a b
    _ = 4 * a + 8 * b := by
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      cases u <;> norm_num <;> ring

variable {I : Type} [DecidableEq I]

theorem square_usage (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (D : Finset I) (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) +
      (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (u : I × Bool → Bool) (z : Bool → I × Bool → Bool)
    (p : I × Bool) (a b : ℝ) :
    (∑ d : Bool, ∑ s : Bool, ∑ k : Bool,
      let q := crossBit D (z d) s
      let y := innerBit R t D q
      let h := repairBit R D (fun i ↦ u i ^^ d) y k
      (if y p then a else 0) + (if q p then b else 0) +
        2 * (if h p then a else 0)) =
      if p.1 ∈ D then 4 * a + 8 * b else 6 * a + 4 * b := by
  by_cases hp : p.1 ∈ D
  · have htp : (twin p).1 ∈ D := by simpa using hp
    have hleg (k : Bool) : (leg R (twin p) k).1 ∉ D :=
      (leg_recover R D htri hD (twin p) htp k).1
    rw [if_pos hp]
    calc
      _ = ∑ d : Bool, ∑ s : Bool, ∑ k : Bool,
          (b + 2 * (if (u p ^^ d) &&
            !(z d (leg R (twin p) k) ^^ s ==
              rightDouble R t D (leg R (twin p) k)) then a else 0)) := by
        apply Fintype.sum_congr
        intro d
        apply Fintype.sum_congr
        intro s
        apply Fintype.sum_congr
        intro k
        simp [crossBit, innerBit, repairBit, hp, hleg,
          not_xor_eq_iff_eq_eqb]
      _ = 4 * a + 8 * b := matched_usage_bits
        (fun d k ↦ z d (leg R (twin p) k))
        (fun k ↦ rightDouble R t D (leg R (twin p) k)) (u p) a b
  · rw [if_neg hp]
    calc
      _ = ∑ d : Bool, ∑ s : Bool, ∑ k : Bool,
          ((if z d p ^^ s == rightDouble R t D p then a else 0) +
          (if z d p ^^ s then b else 0) +
          2 * (if !(u (rootMark R D p) ^^ d) &&
            !(z d p ^^ s == rightDouble R t D p) &&
            (legIndex R D p != k) then a else 0)) := by
        apply Fintype.sum_congr
        intro d
        apply Fintype.sum_congr
        intro s
        apply Fintype.sum_congr
        intro k
        simp [crossBit, innerBit, repairBit, hp, xor_eq_iff_ne_eqb,
          not_xor_eq_iff_eq_eqb]
      _ = 6 * a + 4 * b := unmatched_usage_bits
        (fun d ↦ z d p) (u (rootMark R D p))
        (rightDouble R t D p) (legIndex R D p) a b

#print axioms square_usage

end RailBridge
