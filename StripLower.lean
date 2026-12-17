import StripParity
import StripPlane

/-!
Count the horizontal distance and two units for each change of row.
This count bounds the length of a closed walk on three parallel rows.
A path on two rows gives a closed walk after a return on a third row.
-/

namespace StripGap

open TSPRealTours SelectedCutTours CappedRails

variable {h : ℕ} {W : ℝ}

/-- The cost on the rows before the small offsets. -/
noncomputable def rowCost (W : ℝ) (a b : City h) : ℝ :=
  c W Prod.fst (fun v => v.2.val) a b

private def count (a b : City h) : ℝ :=
  (Nat.dist a.2.val b.2.val : ℝ) + if a.1 = b.1 then 0 else 2

private theorem changes_cost (a : City h) (l : List (City h)) (z : City h) :
    pathCost (fun u v => if u.1 = v.1 then (0:ℝ) else 2) a l z = 2 * changes a l z := by
  induction l generalizing a with
  | nil => by_cases he : a.1 = z.1 <;> simp [changes,he,pathCost]
  | cons b l ih =>
    rw [pathCost,ih b]
    by_cases he : a.1 = b.1 <;> simp [changes,he]
    ring

private theorem count_lower (a : City h) (l : List (City h)) (hcover : ∀ v, v ∈ a :: l) :
    4 * ((h:ℝ)+1) ≤ pathCost count a l a := by
  have hc := coverage_bound a l hcover
  have hp := parity_bound a l
  have hu : 4*(h+1) ≤
      (∑ x : Fin h, crossing (fun u : City h => decide (u.2.val ≤ x.val)) a l a) +
        2 * changes a l a := by omega
  unfold count
  rw [pathCost_add,changes_cost,← sum_crossing_eq_pathCost]
  exact_mod_cast hu

private theorem comparison (hW : 0 ≤ W) (a : City h) (l : List (City h)) (z : City h) :
    W * pathCost count a l z ≤ (W+2) * pathCost (rowCost W) a l z := by
  rw [← pathCost_const_mul,← pathCost_const_mul]
  refine pathCost_mono _ _ ?_ a l z
  intro u v
  have hb : (Nat.dist u.2.val v.2.val : ℝ) ≤ rowCost W u v := by
    rw [ThetaMetric.natDist_cast]
    exact horizontal hW _ _ _ _
  have hu := mul_le_mul_of_nonneg_left hb hW
  dsimp only [count]
  by_cases he : u.1 = v.1
  · rw [if_pos he]
    linarith only [hu,show 0 ≤ rowCost W u v from dist_nonneg]
  · rw [if_neg he]
    linarith only [hu,show W ≤ rowCost W u v from vertical hW he _ _]

/-- A closed walk must cover each row or pay for more row changes. -/
theorem closed_lower (hW : 0 ≤ W) (a : City h) (l : List (City h))
    (hcover : ∀ v, v ∈ a :: l) :
    4 * W * ((h:ℝ)+1) ≤ (W+2) * pathCost (rowCost W) a l a := by
  linarith only [mul_le_mul_of_nonneg_left (count_lower a l hcover) hW,comparison hW a l a]

/-- The two row changes on the return cancel the constant in the closed bound. -/
theorem open_lower (hW : 0 ≤ W) {a z : City h} {l : List (City h)}
    (ha : a = (0,0)) (hz : z = (0,Fin.last h))
    (hcover : ∀ v : City h, v.1 ≠ 2 → v ∈ a :: (l ++ [z])) :
    3 * W * (h:ℝ) ≤ (W+2) * pathCost (rowCost W) a l z := by
  let u : ℕ → City h := fun j => (2,⟨min j h,by omega⟩)
  let back := fun j => (List.range j).reverse.map u
  have hu (j) (hj : j ≤ h) : (u j).2.val = j := min_eq_left hj
  have hb (j) (hj : j ≤ h) : pathCost count (u j) (back j) a ≤ (j:ℝ)+2 := by
    induction j with
    | zero => simp [back,pathCost,count,u,ha,Nat.dist]
    | succ j ih =>
      have he : back (j+1) = u j :: back j := by simp [back,List.range_succ]
      rw [he,pathCost]
      have h₁ : count (u (j+1)) (u j) = 1 := by
        rw [count,hu _ hj,hu _ (by omega),if_pos (show (u (j+1)).1 = (u j).1 from rfl)]
        simp [Nat.dist]
      push_cast
      linarith [ih (by omega)]
  have hall (v : City h) : v ∈ a :: (l ++ z :: u h :: back h) := by
    by_cases hv : v.1 = 2
    · have he : v = u v.2.val := Prod.ext hv (Fin.ext (hu _ (by omega)).symm)
      have hz' : v.2.val < h ∨ v.2.val = h := by omega
      rcases hz' with hvh | hvh
      · have hm : v ∈ back h := List.mem_map.mpr
          ⟨v.2.val,List.mem_reverse.mpr (List.mem_range.mpr hvh),he.symm⟩
        simp [hm]
      · rw [he,hvh]
        simp
    · have hm := hcover v hv
      simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hm ⊢
      tauto
  have hcost := count_lower a _ hall
  have h₂ : count z (u h) = 2 := by simp [count,u,hz,Nat.dist]
  rw [RobustTwoOptWitness.pathCost_split,pathCost,h₂] at hcost
  have h' : 3*(h:ℝ) ≤ pathCost count a l z := by linarith [hb _ le_rfl]
  linarith only [mul_le_mul_of_nonneg_left h' hW,comparison hW a l z]

#print axioms closed_lower
#print axioms open_lower

end StripGap
