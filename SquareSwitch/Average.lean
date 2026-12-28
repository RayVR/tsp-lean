import SquareSwitch.Event

/-!
# The repair bound at every price level

Averaging over all switches pays for the mixed rows.
The allowance excludes four edges at every nonzero level.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

omit [DecidableEq I] in
private theorem trim [Fintype I] (r : I → ℕ) (p : ℕ)
    (hp : ∀ i, 4 * count (r i) ≤ p)
    (hs : 16 * (∑ i, count (r i)) ≤ Fintype.card I * p) :
    16 * (∑ i, r i) ≤ Fintype.card I * (p-4) := by
  have h (i) : p * r i ≤ (p-4) * count (r i) := by
    by_cases he : r i = 0
    · simp [he]
    have hu := hp i
    rw [count,if_neg he] at hu ⊢
    rw [Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    rw [mul_add p,mul_one]
    omega
  by_cases hz : p = 0
  · have hr (i) : r i = 0 := by
      have := hp i
      unfold count at this
      split at this <;> omega
    simp [hr]
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum,← mul_sum] at ht
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  rw [mul_left_comm p]
  refine (Nat.mul_le_mul_left 16 ht).trans ?_
  rw [mul_left_comm 16]
  exact (Nat.mul_le_mul_left (p-4) hs).trans_eq (by ring)

namespace Squares
variable (s : Squares g I) [Fintype V] [Nonempty V] [Fintype I]

def row (A : Finset I) := color (s.mixed A) true

/-- The mixed rows pay at most one sixteenth per unprotected edge. -/
theorem average (hg : Quartic g) (hw : ∀ A, Eight g (s.row A)) (P : Finset E) :
    16 * (∑ A, repairRank g (s.row A) P) ≤ Fintype.card (Finset I) * (P.card - 4) := by
  choose f hf using fun A => labels (connected_of_four_cuts hg.cuts) (s.row A) P
  apply trim
  · exact fun A => ((hf A).bound (hw A)).trans (card_le_card sdiff_subset)
  let D := s.offset P
  let F (A) := count (repairRank g (s.row A) P)
  let H (A : Finset I) (i : I) := s.event (f (A ∆ D)) i
  have hu : ∀ A i, s.fee P i = 4 → H A i + H (A ∆ {i}) i ≤ 1 := by
    intro A i _
    have h : (A ∆ {i}) ∆ D = (A ∆ D) ∆ {i} := by
      rw [symmDiff_assoc,symmDiff_comm ({i} : Finset I),← symmDiff_assoc]
    unfold H
    rw [h]
    exact s.exclusive hg (hf _) (hf _)
  have ht := mean_bound (f := fun A => F (A ∆ D)) (g := H) (s.fee P)
    (fun A => s.total_event hg (hf _) (hw _)) hu
    (fun A i hi => s.save (A := A) hg hi (hf _) (hf _))
    (fun A i => s.event_fee hg (hf _) i)
  rw [s.total_fee, sum_flips D F] at ht
  exact ht

omit [Fintype V] [Nonempty V] in
theorem other (A : Finset I) : color (s.mixed A) false = s.row (A ∆ univ) := by
  ext e
  by_cases h : s.idx e ∈ A <;> cases b : s.bit e <;>
    simp [row,color,mixed,mem_symmDiff,h,b]

/-- The complementary rows have the same total rank. -/
theorem both_rows (hg : Quartic g) (hw : ∀ A, Eight g (s.row A)) (P : Finset E) :
    8 * (∑ A, ∑ b, repairRank g (color (s.mixed A) b) P) ≤
      Fintype.card (Finset I) * (P.card - 4) := by
  simp_rw [Fintype.sum_bool,other]
  rw [sum_add_distrib,sum_flips univ (fun A => repairRank g (s.row A) P)]
  exact le_trans (le_of_eq (by unfold row; ring)) (s.average hg hw P)

end Squares

end
end RailBridge.SquareSwitch
