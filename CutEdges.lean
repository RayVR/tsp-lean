import CheckedWitness
import SparseCutEdges

namespace CheckedWitness
open TSPRealTours SelectedCutTours

variable {n : ℕ} (q : Fin n → Fin n → ℚ) (side : Fin n → Bool) (p : Fin n → ℚ)
    (C B : Finset (Fin n × Fin n))

/-- Record exceptions across the cut in `C` and exceptions on the same side in `B`.
One orientation of each edge suffices. -/
def checkEdges : Bool :=
  decide (∀ i j, q i j = q j i ∧
    ((i ≠ j ∧ side i = side j) ∧ ((i,j) ∉ B ∧ (j,i) ∉ B) → q i j ≤ p i + p j) ∧
    (side i ≠ side j ∧ ((i,j) ∉ C ∧ (j,i) ∉ C) → p i + p j < q i j))

/-- Each edge in `C` adds one crossing to the bound. -/
theorem edge_bound (h : checkEdges q side p C B = true)
    (s : ℕ) (hs : 2 * B.card < (s + 1) * s)
    (r : Fin n) (l : List (Fin n)) (ht : IsTour r l) (h3 : 3 ≤ (r :: l).length)
    (ho : ∀ l', IsTour r l' → pathCost (realCost q) r l r ≤ pathCost (realCost q) r l' r) :
    crossing side r l r ≤ C.card + 2 * s := by
  simp only [checkEdges, decide_eq_true_eq, and_imp] at h
  refine SparseCutEdges.crossing_bound_sparse (realCost q) ?_ side r l ht h3 C B s hs ?_ ho
  · intro i j
    simp [realCost, (h i j).1]
  · intro a b x y ha hx hb hy hax hby hab hba hxy hyx hax' hxa hby' hyb
    have h₁ := (h a x).2.1 hax (ha.trans hx.symm) hax' hxa
    have h₂ := (h b y).2.1 hby (hb.trans hy.symm) hby' hyb
    have h₃ := (h a b).2.2 (by simp [ha, hb]) hab hba
    have h₄ := (h x y).2.2 (by simp [hx, hy]) hxy hyx
    have gap : q a x + q b y < q a b + q x y := by linarith
    unfold realCost
    exact_mod_cast gap

#print axioms edge_bound

#guard checkEdges exCheapColumn.cost exCheapColumn.cut (fun _ => 1) {(0,3), (3,1), (2,3)} ∅
#guard !checkEdges exCheapColumn.cost exCheapColumn.cut (fun _ => 1) {(0,3), (2,3)} ∅
#guard checkEdges exClean.cost exClean.cut (fun i => if i.val < 2 then 0 else 1) ∅ {(1,0)}
#guard !checkEdges exClean.cost exClean.cut (fun i => if i.val < 2 then 0 else 1) ∅ ∅

end CheckedWitness
