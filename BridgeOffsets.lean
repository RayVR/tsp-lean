import BridgeSchedule

/-!
# Reversal cancels the price change inside each path

The bridge counts can differ at a port. Use opposite changes in the two
directions. Only the part of an end exchange on the cap depends on the
direction.
-/

namespace RailBridge.Subdivision.Triangles.CapRow

open Finset

noncomputable section

variable {I : Type} {n : ℕ}

/-- The part of an end exchange on the cap. -/
def capChange (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ)
    (p : I × Bool) : ℝ :=
  c (inner n p) (tip _ (R p)) - c (tip _ p) (tip _ (R p))

/-- The change from the uniform exchange count, after removal of the cap terms. -/
def offset (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ)
    (i : I) (t : ℕ) (q : Bool → ℕ) : ℝ :=
  (∑ a ∈ range (n+2), (demand n t q a : ℝ) * shift R c i a) -
    (3 * t * (∑ a ∈ range (n+2), shift R c i a) +
      ∑ b : Bool, (3 * (q b : ℝ) - 3 * t) * capChange R c (i,b))

private theorem offset_eq (R : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ)
    (i : I) (t : ℕ) (q : Bool → ℕ) (hq : ∀ b, q b ≤ 2*t) :
    offset R c i t q =
      (∑ a ∈ range n, (2 * (t : ℝ) - q false - q true) * shift R c i (a+1)) +
      ∑ b : Bool, (3 * (q b : ℝ) - 3 * t) *
        (shift R c i (if b then n+1 else 0) - capChange R c (i,b)) := by
  have hint : (∑ a ∈ range n, (demand n t q (a+1) : ℝ) * shift R c i (a+1)) =
      ∑ a ∈ range n, (5 * (t : ℝ) - q false - q true) * shift R c i (a+1) := by
    refine sum_congr rfl fun a ha => ?_
    have := mem_range.mp ha
    have := hq true
    have := hq false
    rw [demand,if_neg (by omega),if_neg (by omega),Nat.cast_sub (by omega),
      Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  unfold offset
  rw [sum_range_succ,sum_range_succ' _ n,hint,sum_range_succ,sum_range_succ' _ n]
  simp only [demand,if_pos,if_true,if_false,not_false_eq_true,Bool.false_eq_true,
    Nat.succ_ne_zero,Nat.cast_mul,Nat.cast_ofNat,Fintype.sum_bool,← mul_sum]
  ring

theorem offset_add (R W : Equiv.Perm (I × Bool)) (c : City I (n+2) → City I (n+2) → ℝ)
    (hs : ∀ u v, c u v = c v u) (i : I) (t : ℕ) {q q' : Bool → ℕ}
    (hq : ∀ b, q b + q' b = 2*t) :
    offset R c i t q + offset W c i t q' = 0 := by
  have hw (a : ℕ) (ha : a < n+3) : word R n i (a+1) = word W n i (a+1) := by
    simp [word,ha]
  have hfirst (a : ℕ) (ha : a < n) : shift R c i (a+1) = shift W c i (a+1) := by
    unfold shift jump leg
    rw [hw a (by omega),hw (a+1) (by omega),hw (a+2) (by omega),hw (a+3) (by omega)]
  have hend (b : Bool) :
      shift R c i (if b then n+1 else 0) - capChange R c (i,b) =
        shift W c i (if b then n+1 else 0) - capChange W c (i,b) := by
    obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := ends_cost R c hs i
    obtain ⟨w₁,w₂,_,_,w₃,w₄⟩ := ends_cost W c hs i
    cases b
    · simp only [Bool.false_eq_true,if_false,shift,capChange,h₁,w₁,h₃,w₃]
      have hj : jump R c i 1 = jump W c i 1 :=
        congrArg₂ c (hw 0 (by omega)) (hw 2 (by omega))
      have hl : leg R c i 2 = leg W c i 2 :=
        congrArg₂ c (hw 1 (by omega)) (hw 2 (by omega))
      rw [hj,hl]
      ring
    simp only [if_true,shift,capChange,h₂,w₂,h₄,w₄]
    have hj : jump R c i (n+1) = jump W c i (n+1) :=
      congrArg₂ c (hw n (by omega)) (hw (n+2) (by omega))
    have hl : leg R c i (n+1) = leg W c i (n+1) :=
      congrArg₂ c (hw n (by omega)) (hw (n+1) (by omega))
    rw [hj,hl]
    ring
  have hreal (b) : (q b : ℝ) + q' b = 2 * t := by exact_mod_cast hq b
  rw [offset_eq R c i t q (fun b => by have := hq b; omega),
    offset_eq W c i t q' (fun b => by have := hq b; omega),add_add_add_comm,
    ← sum_add_distrib,← sum_add_distrib]
  conv_rhs => rw [← zero_add (0 : ℝ)]
  congr 1
  · refine sum_eq_zero fun a ha => ?_
    rw [hfirst a (mem_range.mp ha),← add_mul]
    exact mul_eq_zero_of_left (by linarith [hreal false,hreal true]) _
  refine sum_eq_zero fun b _ => ?_
  rw [hend,← add_mul]
  exact mul_eq_zero_of_left (by linarith [hreal b]) _

#print axioms offset_add

end

end RailBridge.Subdivision.Triangles.CapRow
