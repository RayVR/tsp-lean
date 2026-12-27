import BlockCovers.Sparse
import OddRings.Nine
import SixBlocks.SixCities
import SixBlocks.EightCities

/-!
# Proper subsets of the three small blocks

A Boolean label selects a subset of the cities. The kernel checks
the internal edge count on each such subset.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

theorem sparse_six : Sparse corners := by
  have h : ∀ a b c d e f : Bool,
      let z := fun w : Hub => if w.1 then ![d,e,f] w.2 else ![a,b,c] w.2
      3 ≤ minority z false → minority z false < 6 →
      (∑ e, if z (corners e).1 ∧ z (corners e).2 then 1 else 0) + 3 < 2 * minority z false := by
    decide +kernel
  intro y
  have hy : y = (fun a b c d e f : Bool => fun w : Hub => if w.1 then ![d,e,f] w.2 else ![a,b,c] w.2)
      (y (false,0)) (y (false,1)) (y (false,2)) (y (true,0)) (y (true,1)) (y (true,2)) := by
    funext ⟨b,i⟩
    cases b <;> fin_cases i <;> rfl
  rw [hy]
  exact h _ _ _ _ _ _

#print axioms sparse_six

theorem sparse_eight : Sparse eight_edges := by
  have h : ∀ a b c d e f h i : Bool,
      let z := ![a,b,c,d,e,f,h,i]
      3 ≤ minority z false → minority z false < 8 →
      (∑ e, if z (eight_edges e).1 ∧ z (eight_edges e).2 then 1 else 0) + 3 < 2 * minority z false := by
    decide +kernel
  intro y
  have hy : y = (fun a b c d e f h i : Bool => ![a,b,c,d,e,f,h,i])
      (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) := by
    funext i
    fin_cases i <;> rfl
  rw [hy]
  exact h _ _ _ _ _ _ _ _

#print axioms sparse_eight

theorem sparse_nine : Sparse OddRing.pole := by
  have h : ∀ a b c d e f h i j : Bool,
      let z := ![a,b,c,d,e,f,h,i,j]
      3 ≤ minority z false → minority z false < 9 →
      (∑ e, if z (OddRing.pole e).1 ∧ z (OddRing.pole e).2 then 1 else 0) + 3 < 2 * minority z false := by
    decide +kernel
  intro y
  have hy : y = (fun a b c d e f h i j : Bool => ![a,b,c,d,e,f,h,i,j])
      (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8) := by
    funext i
    fin_cases i <;> rfl
  rw [hy]
  exact h _ _ _ _ _ _ _ _ _

#print axioms sparse_nine

end
end RailBridge.SixBlock.Cover
