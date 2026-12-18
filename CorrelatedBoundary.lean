import ShorePaths
import BoundaryCoupling
import SwitchShore
import TourSymmetry

/-!
# The joint distribution of the four ends of two exterior paths

A common distribution couples the four labels in each tour of the smaller problem.
The marginals give the required edge counts after reassembly.
-/

namespace FractionalCuts
open Finset TourHull BoundaryCoupling
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The path and coverage constraints suffice for the specified marginals. -/
theorem lift_marker_marginals (r : V) (S : Finset V) (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card)
    (g : Fin 3 ≃ ↥S) {P : Equiv.Perm (Fin 2 ⊕ {v // v ∉ S})}
    (hp : P.IsCycleOn Set.univ) (t : Fin 4 → Fin 3 → ℝ)
    (hn : ∀ s i, 0 ≤ t s i) (hrow : ∀ s, ∑ i, t s i = 1)
    (hfirst : ∀ i, t 0 i + t 1 i ≤ 1) (hsecond : ∀ i, t 2 i + t 3 i ≤ 1)
    (hcover : ∀ i, 1 ≤ ∑ s, t s i) :
    ∃ z ∈ convexHull ℝ (points r),
      (∀ a b : {v // v ∉ S}, z a b = (permEdge P (.inr a) (.inr b) : ℝ)) ∧
      ∀ (i : Fin 3) (b : {v // v ∉ S}),
        z (g i) b = ∑ s, if markerEnd P (.inl 0) (.inl 1) s = .inr b then t s i else 0 := by
  obtain ⟨w,hw,hsum,hvalid,hm⟩ := boundary_coupling t hn hrow hfirst hsecond hcover
  choose! Z hz ho hl using fun j hj => point_of_labeled_ends r S hs hc g hp
    (boundaryColors j) (hvalid j hj).1 (hvalid j hj).2.1 (hvalid j hj).2.2
  let A := univ.filter fun j => 0 < w j
  have hzero : ∀ j ∈ univ, j ∉ A → w j = 0 := by
    intro j _ hj
    exact le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) (hw j)
  have htotal : ∑ j ∈ A, w j = 1 :=
    (sum_subset (subset_univ A) hzero).trans hsum
  refine ⟨∑ j, w j • Z j,?_,?_,?_⟩
  · have hsub : (∑ j ∈ A, w j • Z j) = ∑ j, w j • Z j :=
      sum_subset (subset_univ A) fun j hj h => by rw [hzero j hj h,zero_smul]
    rw [← hsub]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) htotal
      (fun j hj => subset_convexHull ℝ _ (hz j (mem_filter.mp hj).2))
  · intro a b
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ = ∑ j, w j * (permEdge P (.inr a) (.inr b) : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        rcases (hw j).eq_or_lt with hj | hj
        · rw [← hj,zero_mul,zero_mul]
        rw [ho j hj]
      _ = _ := by rw [← sum_mul,hsum,one_mul]
  intro i b
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ = ∑ j, w j * (labeledEnds P (.inl 0) (.inl 1) (boundaryColors j) i (.inr b) : ℝ) := by
      refine sum_congr rfl fun j _ => ?_
      rcases (hw j).eq_or_lt with hj | hj
      · rw [← hj,zero_mul,zero_mul]
      rw [hl j hj]
    _ = _ := by
      simp only [labeledEnds,Nat.cast_sum,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      by_cases h : markerEnd P (.inl 0) (.inl 1) s = .inr b
      · simpa [h] using hm s i
      simp [h]

/-- Each exterior tour can have different marginals.
Their weighted sums across tours must equal the initial boundary. -/
theorem hull_of_marker_marginals (r : V) (S : Finset V) (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card)
    (g : Fin 3 ≃ ↥S) {y : V → V → ℝ} (hy : SubtourFeasible y)
    {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (P : I → Equiv.Perm (Fin 2 ⊕ {v // v ∉ S})) (hp : ∀ j, (P j).IsCycleOn Set.univ)
    (he : ∀ a b : {v // v ∉ S}, (∑ j, w j * permEdge (P j) (.inr a) (.inr b)) = y a b)
    (t : I → Fin 4 → Fin 3 → ℝ)
    (hn : ∀ j s i, 0 ≤ t j s i) (hrow : ∀ j s, ∑ i, t j s i = 1)
    (hfirst : ∀ j i, t j 0 i + t j 1 i ≤ 1) (hsecond : ∀ j i, t j 2 i + t j 3 i ≤ 1)
    (hcover : ∀ j i, 1 ≤ ∑ s, t j s i)
    (hboundary : ∀ (i : Fin 3) (b : {v // v ∉ S}), (∑ j, w j *
      ∑ s, if markerEnd (P j) (.inl 0) (.inl 1) s = .inr b then t j s i else 0) = y (g i) b) :
    y ∈ convexHull ℝ (points r) := by
  choose Z hz ho hl using fun j => lift_marker_marginals r S hs hc g (hp j)
    (t j) (hn j) (hrow j) (hfirst j) (hsecond j) (hcover j)
  let z := ∑ j, w j • Z j
  have hzh : z ∈ convexHull ℝ (points r) :=
    (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hsum (fun j _ => hz j)
  have hzf := hull_feasible hzh
  have hout : ∀ a ∉ S, ∀ b, z a b = y a b := by
    intro a ha b
    by_cases hb : b ∈ S
    · obtain ⟨i,hi⟩ := g.surjective ⟨b,hb⟩
      have hil : (g i).val = b := congrArg Subtype.val hi
      rw [hzf.symm,hy.symm,← hil]
      simp only [z,sum_apply,Pi.smul_apply,smul_eq_mul]
      exact (sum_congr rfl fun j _ =>
        congrArg (w j * ·) (hl j i ⟨a,ha⟩)).trans (hboundary i ⟨a,ha⟩)
    simp only [z,sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (sum_congr rfl fun j _ =>
      congrArg (w j * ·) (ho j ⟨a,ha⟩ ⟨b,hb⟩)).trans (he ⟨a,ha⟩ ⟨b,hb⟩)
  rwa [← eq_of_balanced_shore S hzf hy hout (onShoreBalanced_three S _ hs)
    (onShoreBalanced_three S _ hs)]

#print axioms lift_marker_marginals
#print axioms hull_of_marker_marginals
end
end FractionalCuts
