import KFivePatterns
import CutParityTriangle

/-!
# Exact counts for the three lists of internal edges

Each list has 24 samples.
At each child each of the six pairs occurs four times.
Each internal edge occurs at most 14 times, with the two copies of a double edge in the count.
-/

namespace CutParityLaw.KFive

open Finset

private def frequency (k : Fin 3) (s : Fin 4) : ℕ :=
  if k = 0 then if s = 3 then 0 else 4
  else if s = 3 then 4 else if s = (if k = 1 then 1 else 0) then 8 else 0

private theorem frequency_eq (k : Fin 3) (s : Fin 4) (b : Bool) :
    (frequency k s : ℝ) = 24 * corner k s b := by
  fin_cases k <;> fin_cases s <;> simp +decide [frequency,corner] <;> norm_num

private theorem root_count (k : Fin 3) (s : Fin 4) (b : Bool) :
    (∑ x : Sample, if parent k x = (s,b) then 1 else 0 : ℕ) = frequency k s := by
  simp only [Sample,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  decide +revert

theorem load (k : Fin 3) (i j : Fin 4) : ∑ x, uses k x i j ≤ 14 := by
  simp only [Sample,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  decide +revert

private theorem pair_count (k : Fin 3) (i : Fin 4) (s : Fin 4) (b : Bool) :
    (∑ x : Sample, if ∀ j, child (parent k x) (uses k x) i j = stateBit s b j
      then 1 else 0 : ℕ) = frequency 0 s := by
  simp only [Sample,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool]
  decide +revert

theorem parent_count (k : Fin 3) (s : Fin 4) (b : Bool) :
    (∑ x : Sample, if parent k x = (s,b) then (1 : ℝ) else 0) = 24 * corner k s b := by
  rw [← frequency_eq]
  exact_mod_cast root_count k s b

theorem child_count (k : Fin 3) (i : Fin 4) (s : Fin 4) (b : Bool) :
    (∑ x : Sample, if ∀ j, child (parent k x) (uses k x) i j = stateBit s b j
      then (1 : ℝ) else 0) = 24 * corner 0 s b := by
  rw [← frequency_eq]
  exact_mod_cast pair_count k i s b

#print axioms load
#print axioms parent_count
#print axioms child_count

end CutParityLaw.KFive
