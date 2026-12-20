import SquareOddLift
import SquarePairCost

/-!
# Circle capacity on selected fibers

A matching table keeps the internal matchings on a selected set of fibers.
The table is symmetric, has zero on the diagonal, and is nonnegative.
Each cut of weight less than two is constant on each fiber in the set.
The objective value is the sum of the selected matching cost and the selected pair costs.
-/

namespace FundamentalMatch

open Finset FractionalCuts

/-- The internal matching table on the fibers in `U`, and zero on other rows. -/
noncomputable def circleCapacity {W F : Type} [DecidableEq W] [DecidableEq F]
    (pi : W → F) (U : Finset F) (M H : W → W) (p q : W) : ℝ :=
  if pi p ∈ U then table M H H 0 p q else 0

private lemma table_zero_eq {W : Type} [DecidableEq W] (M H L : W → W) (p q : W) :
    table M H L 0 p q = table M H H 0 p q := by
  simp [table]

lemma table_zero_eq_zero_of_ne_pi {W F : Type} [DecidableEq W]
    {M H L : W → W} {pi : W → F} (hMi : Internal pi M) (hHi : Internal pi H)
    {p q : W} (hne : pi p ≠ pi q) :
    table M H L 0 p q = 0 := by
  have h1 : q ≠ M p := fun h => hne (h ▸ (hMi p).symm)
  have h2 : q ≠ H p := fun h => hne (h ▸ (hHi p).symm)
  simp [table, h1, h2]

variable {I W F : Type} [Fintype I] [Fintype W] [DecidableEq W]
    [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H L : W → W} {pi : W → F}
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

section
include hM hH hMi hHi

omit [Fintype W] in
/-- The table `circleCapacity` is symmetric, has zero on the diagonal, and is nonnegative. -/
theorem circle_capacity_valid (U : Finset F) :
    (∀ p q, circleCapacity pi U M H p q = circleCapacity pi U M H q p) ∧
    (∀ p, circleCapacity pi U M H p p = 0) ∧
    (∀ p q, 0 ≤ circleCapacity pi U M H p q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    by_cases hp : pi p ∈ U <;> by_cases hq : pi q ∈ U
    · simp only [circleCapacity, hp, hq, if_true]
      exact table_symm hM.1 hH.1 hH.1 0 p q
    · have hne : pi p ≠ pi q := fun h => hq (h ▸ hp)
      simp only [circleCapacity, hp, hq, if_true, if_false]
      exact table_zero_eq_zero_of_ne_pi (L := H) hMi hHi hne
    · have hne : pi q ≠ pi p := fun h => hp (h ▸ hq)
      simp only [circleCapacity, hp, hq, if_true, if_false]
      exact (table_zero_eq_zero_of_ne_pi (L := H) hMi hHi hne).symm
    · simp [circleCapacity, hp, hq]
  · intro p
    by_cases hp : pi p ∈ U
    · simp only [circleCapacity, hp, if_true]
      exact table_diag 0 hM.2 hH.2 hH.2 p
    · simp [circleCapacity, hp]
  · intro p q
    by_cases hp : pi p ∈ U
    · simp only [circleCapacity, hp, if_true]
      exact table_nonneg (by norm_num) (by norm_num) p q
    · simp [circleCapacity, hp]

end

section
include hM hH hL hMi hHi he hc hcomm hv hw

/-- A cut of weight less than two is constant on each fiber in `U`. -/
theorem circle_capacity_cut (U : Finset F) (f : W → Bool) :
    2 ≤ cutWeight (circleCapacity pi U M H) (univ.filter fun p => f p) ∨
    ∃ g : F → Bool, ∀ p, pi p ∈ U → g (pi p) = f p := by
  let S : Finset W := univ.filter fun p => pi p ∈ U ∧ f p = true
  let T : Finset W := univ.filter fun p => f p
  have hcompl (A : Finset W) (val : W → ℝ) :
      ∑ q ∈ Aᶜ, val q = ∑ q : W, if q ∉ A then val q else 0 := by
    rw [← sum_filter]
    congr 1
    ext q
    simp
  have hcut :
      cutWeight (squareTable v M H L (fun _ => 0)) S =
        cutWeight (circleCapacity pi U M H) T := by
    unfold cutWeight crossWeight
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hfp : f p = true
    · by_cases hpU : pi p ∈ U
      · simp only [hfp, hpU, and_self, if_true]
        rw [hcompl S, hcompl T]
        refine sum_congr rfl fun q _ => ?_
        by_cases hqU : pi q ∈ U
        · have hmem : q ∉ S ↔ q ∉ T := by
            simp [S, T, hqU]
          simp only [hmem, squareTable, circleCapacity, hpU, if_true, table_zero_eq]
        · have hne : pi p ≠ pi q := fun h => hqU (h ▸ hpU)
          have h1 : squareTable v M H L (fun _ => 0) p q = 0 :=
            table_zero_eq_zero_of_ne_pi (L := L) hMi hHi hne
          have h2 : circleCapacity pi U M H p q = 0 := by
            simp only [circleCapacity, hpU, if_true]
            exact table_zero_eq_zero_of_ne_pi (L := H) hMi hHi hne
          simp [h1, h2]
      · simp [hpU, hfp, circleCapacity]
    · simp [hfp]
  rcases square_cut_cases hM hH hL hMi hHi he hc hcomm hv hw (fun _ => 0)
      (fun _ => le_refl 0) (fun _ => by norm_num) S with hge | ⟨g, hg⟩
  · exact Or.inl (hcut ▸ hge)
  · refine Or.inr ⟨g, fun p hpU => ?_⟩
    have hiff : g (pi p) = true ↔ f p = true := by
      simpa [S, hpU] using hg p
    cases hgp : g (pi p) <;> cases hfp : f p <;> simp_all

end

section
include hMi hHi hv

/-- The objective of `circleCapacity` is equal to the sum of the selected matching and pair costs. -/
theorem circle_capacity_cost (U : Finset F)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) :
    objective c (circleCapacity pi U M H) =
      (∑ p, if pi p ∈ U then c p (M p) else 0) / 2 +
      ∑ i, ∑ b, if pi (v (i,b,false)) ∈ U then c (v (i,b,false)) (v (i,b,true)) else 0 := by
  let L' : W → W := fun p => v ((v.symm p).1, !(v.symm p).2.1, (v.symm p).2.2)
  have hw' : ∀ i b d, L' (v (i,b,d)) = v (i,!b,d) := fun i b d => by simp [L']
  let c' : W → W → ℝ := fun p q => if pi p ∈ U ∧ pi q ∈ U then c p q else 0
  have cs' : ∀ p q, c' p q = c' q p := by
    intro p q
    by_cases hp : pi p ∈ U <;> by_cases hq : pi q ∈ U <;> simp [c', hp, hq, cs]
  have hobj :
      objective c (circleCapacity pi U M H) =
        objective c' (squareTable v M H L' (fun _ => 0)) := by
    unfold objective
    congr 1
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases hp : pi p ∈ U
    · by_cases hq : pi q ∈ U
      · simp [circleCapacity, squareTable, c', hp, hq, table_zero_eq]
      · have hne : pi p ≠ pi q := fun h => hq (h ▸ hp)
        simp [circleCapacity, squareTable, c', hp, hq,
          table_zero_eq_zero_of_ne_pi (L := H) hMi hHi hne]
    · simp [circleCapacity, c', hp]
  rw [hobj, square_pair_cost v M H L' hv hw' (fun _ => 0) c' cs']
  congr 1
  · congr 1
    refine sum_congr rfl fun p _ => ?_
    simp [c', hMi p]
  · refine sum_congr rfl fun i _ => ?_
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    refine sum_congr rfl fun b _ => ?_
    have hpi : pi (v (i,b,true)) = pi (v (i,b,false)) := by
      simpa [hv i b false] using hHi (v (i,b,false))
    simp [c', hpi]

end

#print axioms circle_capacity_valid
#print axioms circle_capacity_cut
#print axioms circle_capacity_cost

end FundamentalMatch
