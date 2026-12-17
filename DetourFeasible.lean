import DetourCuts
import DetourEvents
import CutObjectives

/-!
Two times the test mass is a lower bound on the weight of each singleton cut.
The exact total weight forces equality at each vertex and zero on each diagonal.
The cuts on pairs then give the upper box bounds.
-/

namespace PrismDetour
open Finset FractionalCuts CutObjectives LiftedSubtour TSPRealTours

private theorem feasible_of_cuts_total {V : Type} [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) (q : ℝ) (hq : 0 ≤ q) (x : V → V → ℝ)
    (hs : ∀ i j, x i j = x j i) (hn : ∀ i j, 0 ≤ x i j)
    (ht : objective (fun _ _ => 1) x = (Fintype.card V : ℝ) * q)
    (hc : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      2*q ≤ objective (fun u v => if f u ≠ f v then 1 else 0) x) :
    feasible q x := by
  have cut (A : Finset V) (ha : A.Nonempty) (hA : A.card ≤ 2) : 2*q ≤ cutWeight x A := by
    have hnu : A ≠ univ := by
      intro h
      rw [h,card_univ] at hA
      omega
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ : ∃ b, b ∉ A := by
      by_contra! hall
      exact hnu (eq_univ_iff_forall.mpr hall)
    rw [← objective_delta hs]
    exact hc (fun i => decide (i ∈ A)) ⟨a,b,by simp [ha,hb]⟩
  have hsingle (i : V) : 2*q ≤ ∑ j ∈ ({i} : Finset V)ᶜ, x i j := by
    simpa [cutWeight,crossWeight] using cut {i} (by simp) (by simp)
  have split_row (i : V) :
      x i i + ∑ j ∈ ({i} : Finset V)ᶜ, x i j = ∑ j, x i j := by
    simpa only [sum_singleton] using sum_add_sum_compl {i} (x i)
  have hle (i : V) (_ : i ∈ univ) : 2*q ≤ ∑ j, x i j := by
    rw [← split_row i]
    exact (hsingle i).trans (le_add_of_nonneg_left (hn i i))
  have heq : ∑ _i : V, 2*q = ∑ i : V, ∑ j, x i j := by
    simp only [objective,one_mul] at ht
    rw [sum_const,card_univ,nsmul_eq_mul]
    linarith
  have row (i : V) : ∑ j, x i j = 2*q :=
    ((sum_eq_sum_iff_of_le hle).mp heq i (mem_univ i)).symm
  have diag (i : V) : x i i = 0 := by
    linarith only [row i,split_row i,hsingle i,hn i i]
  refine ⟨hq,hn,?_,hs,diag,row,?_⟩
  · intro i j
    by_cases hij : i = j
    · simpa [hij,diag] using hq
    let A : Finset V := {i,j}
    have hcut := cut A (by simp [A]) (by simp [A,hij])
    have hi := sum_add_sum_compl A (x i)
    have hj := sum_add_sum_compl A (x j)
    simp only [cutWeight,crossWeight] at hcut
    simp only [A,sum_insert (by simp [hij] : i ∉ ({j} : Finset V)),sum_singleton,
      diag,row,zero_add,add_zero,hs j i] at hcut hi hj
    linarith
  · intro f hf
    simpa only [objective,sum_filter,ite_mul,one_mul,zero_mul] using hc f hf

variable {I : Type} [LinearOrder I] [Fintype I]

private theorem weight_sum (σ : Equiv.Perm I) (w : I → I → ℝ)
    (hs : ∀ i j, w i j = w j i) (hz : ∀ i, w i i = 0)
    (q : ℝ) (hr : ∀ i, ∑ j, w i j = q)
    (c : City I → City I → ℝ) (hc : ∀ u v, c u v = c v u) (a : ℝ)
    (hcost : ∀ i j, i ≠ j →
      pathCost c (anchor i) (interior i j) (anchor (σ i)) =
        if i < j then 2*a else a) :
    objective c (liftEdges σ w) = (3*a/2) * (Fintype.card I : ℝ) * q := by
  let f (i j : I) := w i j * pathCost c (anchor i) (interior i j) (anchor (σ i))
  have pair (i j : I) : f i j + f j i = 3*a*w i j := by
    by_cases hij : i = j
    · simp [hij,f,hz]
    unfold f
    rw [hcost _ _ hij,hcost _ _ (Ne.symm hij),hs j i]
    rcases lt_or_gt_of_ne hij with h|h <;> simp [h,not_lt_of_gt h] <;> ring
  have hsum : (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) =
      (Fintype.card I : ℝ) * (3*a*q) := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib,pair,← mul_sum,hr]
    simp
    ring
  rw [sum_comm (f := fun i j => f j i)] at hsum
  rw [objective_liftEdges σ w hs hz c hc]
  change ∑ i, ∑ j, f i j = _
  linarith

/-- Each scaled fractional perfect matching gives a feasible prism table of cost `12 |I| q`. -/
theorem fractional [Nonempty I] (σ : Equiv.Perm I) (hc : Connected σ)
    (q : ℝ) (hq : 0 ≤ q) (w : I → I → ℝ) (hn : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (hz : ∀ i, w i i = 0)
    (hr : ∀ i, ∑ j, w i j = q) :
    feasible q (liftEdges σ w) ∧
    objective CombGap.cost (liftEdges σ w) = 12 * (Fintype.card I : ℝ) * q := by
  constructor
  · have hcard : Fintype.card (City I) = 6 * Fintype.card I := by
      simp [City,Col]
      ring
    apply feasible_of_cuts_total (by rw [hcard]; have := Fintype.card_pos (α := I); omega) q hq
    · intro i j
      have he : event σ (i,j) = event σ (j,i) := by ext; simp [event,uses,or_comm]
      rw [liftEdges,liftEdges,he]
    · intro i j
      exact sum_nonneg fun _ _ => hn _ _
    · rw [weight_sum σ w hs hz q hr _ (fun _ _ => rfl) 4,hcard]
      · push_cast
        ring
      · intro i j _
        by_cases hij : i < j <;> norm_num [interior,hij,pathCost]
    · intro f hf
      rw [objective_liftEdges σ w hs hz _ (by intro u v; simp only [ne_comm (a := f u)])]
      simp_rw [← TourDecomposition.crossing_eq_pathCost]
      exact detour_cut_bound σ hc q hq w hn hs hz hr f hf
  · rw [weight_sum σ w hs hz q hr _ CombGap.symm 8]
    · norm_num
    · intro i j hij
      by_cases h : i < j <;>
        norm_num [anchor,interior,h,pathCost,CombGap.cost,hij,Ne.symm hij,
          show (0 : Fin 3) ≠ 2 by decide]

#print axioms fractional
end PrismDetour
