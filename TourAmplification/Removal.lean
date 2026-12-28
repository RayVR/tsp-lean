import TourAmplification.Edges
import EndCycle

/-!
# A fractional branch after removal of one edge
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}
    {s t r : V} {d : ℕ} {G : ℝ}

/-- Delete the full mass of the pair. -/
def residual (x : V → V → ℝ) (s t i j : V) :=
  x i j - x s t * edgeInd s t i j

theorem residual_entry (hx : SubtourFeasible x) (h : s ≠ t) (i j : V) :
    residual x s t i j = 0 ∨ residual x s t i j = x i j := by
  by_cases hf : i = s ∧ j = t
  · rcases hf with ⟨rfl,rfl⟩
    simp [residual,edgeInd,h]
  by_cases hb : i = t ∧ j = s
  · rw [hb.1,hb.2]
    left
    simp [residual,edgeInd,h,hx.symm t s]
  right
  simp [residual,edgeInd,hf,hb]

theorem residual_symm (hx : SubtourFeasible x) (s t i j : V) :
    residual x s t i j = residual x s t j i := by
  rw [residual,residual,hx.symm i j,edgeInd_symm]

theorem residual_zero (hx : SubtourFeasible x) (h : s ≠ t) (i : V) :
    residual x s t i i = 0 := by
  rcases residual_entry hx h i i with he|he
  · exact he
  · exact he.trans (hx.diag_zero _)

theorem residual_value (hs : ∀ i j, c i j = c j i) (x : V → V → ℝ)
    (s t : V) : objective c (residual x s t) = objective c x - x s t * c s t := by
  have hr : x = (fun i j => residual x s t i j + x s t * edgeInd s t i j) := by
    funext i j
    simp [residual]
  have hv := congrArg (fun y => objective y c) hr
  dsimp only at hv
  rw [objective_add c (residual x s t) (fun i j => x s t * edgeInd s t i j),
    objective_mul,objective_edge_value hs,objective_comm x c,objective_comm (residual x s t) c] at hv
  linarith

theorem residual_cut (hx : SubtourFeasible x) (s t : V) (U : Finset V) :
    cutWeight (residual x s t) U = cutWeight x U - x s t * delta U s t := by
  rw [← objective_delta (residual_symm hx s t),← objective_delta hx.symm,
    residual_value (delta_symm _)]

theorem removed_data (hx : SubtourFeasible x) (h : s ≠ t)
    (hd : NatScaled d x) (he : ∃ k : ℕ, Even k ∧ (d : ℝ) * x s t = k)
    (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j) :
    Data d Subtype.val (label (residual x s t)) (label c)
      (objective c x - x s t * c s t) := by
  rw [← residual_value hs]
  refine pair_data (residual_symm hx s t) (residual_zero hx h) ?_ ?_ ?_ hs hn
  · intro i j
    rcases residual_entry hx h i j with hi|hi
    · exact hi.ge
    · rw [hi]; exact hx.nonneg i j
  · intro i j
    rcases residual_entry hx h i j with hi|hi
    · exact ⟨0,by simp [hi]⟩
    · rw [hi]; exact hd _ _
  · intro U
    obtain ⟨k,hk,hk'⟩ := evenScaledCuts_of_feasible hx hd U
    rw [residual_cut hx,mul_sub,hk',← mul_assoc]
    unfold delta
    split
    · obtain ⟨m,hm,hm'⟩ := he
      rw [hm',mul_one]
      have hle : m ≤ k := by
        have hn : 0 ≤ (d : ℝ) * cutWeight (residual x s t) U := by
          refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
          rcases residual_entry hx h i j with hi|hi
          · exact hi.ge
          · rw [hi]; exact hx.nonneg i j
        rw [residual_cut hx,mul_sub,hk',← mul_assoc,hm'] at hn
        unfold delta at hn
        split at hn
        · exact_mod_cast (show (m : ℝ) ≤ k by linarith)
        · contradiction
      exact ⟨k-m,by rw [Nat.even_iff] at hk hm ⊢; omega,(Nat.cast_sub hle).symm⟩
    · exact ⟨k,hk,by simp⟩

theorem removed_cut (hv : 3 ≤ Fintype.card V) (hx : SubtourFeasible x) (h : s ≠ t)
    (f : V → Bool) (hf : Nonconstant f) :
    (if f s = f t then 2 else 1) ≤ mass Subtype.val (label (residual x s t)) f := by
  obtain ⟨u,v,hf⟩ := hf
  let U := univ.filter (fun i => f i)
  have ha : U.Nonempty ∧ U ≠ univ := by
    have hmem (i) : i ∈ U ↔ f i = true := by simp [U]
    have hboth (a b : V) (ha : f a = true) (hb : f b = false) : U.Nonempty ∧ U ≠ univ := by
      refine ⟨⟨a,(hmem a).mpr ha⟩,fun h => ?_⟩
      have := (hmem b).mp (h.symm ▸ mem_univ b)
      simp [hb] at this
    cases hu : f u <;> cases hv : f v <;> first | exact hboth _ _ hu hv | exact hboth _ _ hv hu |
      exact (hf (hu.trans hv.symm)).elim
  have hl := hx.subtour U ha.1 ha.2
  have hu := HalfCuts.subtour_edge_le_one hv hx h
  rw [mass_pairs (residual_symm hx _ _) (residual_zero hx h),residual_cut hx]
  have he : delta U s t = if f s = f t then 0 else 1 := by simp [U,delta]
  change _ ≤ cutWeight x U - x s t * delta U s t
  rw [he]
  split <;> linarith

end
end TourAmplification
