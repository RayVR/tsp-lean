import SAPrismGauge
import SubtourSquares

/-!
The subtour system for sums of squares stays the same after a change of vertex labels.
-/

namespace SquareRelabel

open Finset Localizing SubtourSquares StandardSA LiftedSubtour

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [LinearOrder V] [DecidableEq W]

omit [Fintype V] [Fintype W] [LinearOrder V] in
private theorem image_budget (e : V ≃ W) {d : ℕ} {S : Finset (V × V)}
    (hS : S.card ≤ d) :
    (S.image (e.prodCongr e)).card ≤ d := by
  rw [card_image_of_injective _ (e.prodCongr e).injective]
  exact hS

omit [LinearOrder V] in
private theorem cutEdges_image (e : V ≃ W) (f : V → Bool) :
    (cutEdges f).image (e.prodCongr e) =
      cutEdges (fun w => f (e.symm w)) := by
  ext z
  simp only [cutEdges, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hz
    refine ⟨(e.symm z.1, e.symm z.2), ?_, ?_⟩
    · simpa using hz
    · simp

private theorem subtourResidual_pull (e : V ≃ W) (m : Finset (W × W) → ℝ)
    (f : V → Bool) (U : Finset (V × V)) :
    subtourResidual (SAPrismGauge.pullMoment e m) f U =
      subtourResidual m (fun w => f (e.symm w)) (U.image (e.prodCongr e)) := by
  unfold subtourResidual Localizing.linearResidual SAPrismGauge.pullMoment
  rw [← cutEdges_image e f]
  rw [sum_image]
  · refine congrArg (-2 * m (U.image (e.prodCongr e)) + ·) ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [image_insert]
  · intro a _ b _ hab
    exact (e.prodCongr e).injective hab

/-- A change of labels keeps each condition in `SubtourSOS`. -/
theorem subtourSOS_comap {d : ℕ} (e : V ≃ W) {m : Finset (W × W) → ℝ}
    (h : SubtourSOS d m) :
    SubtourSOS d (SAPrismGauge.pullMoment e m) where
  norm := by simp [SAPrismGauge.pullMoment, h.norm]
  psd := by
    intro T _ S y hS
    have hp := h.psd T (fun i => (S i).image (e.prodCongr e)) y
      (fun i => image_budget (d := d + 1) e (hS i))
    simpa only [SAPrismGauge.pullMoment, image_union] using hp
  subtour_psd f hf := by
    let g : W → Bool := fun w => f (e.symm w)
    have hg : ∃ a b : W, g a ≠ g b := by
      obtain ⟨a, b, hab⟩ := hf
      exact ⟨e a, e b, by simpa [g] using hab⟩
    have hp := h.subtour_psd g hg
    intro T _ S y hS
    have hq := hp T (fun i => (S i).image (e.prodCongr e)) y
      (fun i => image_budget e (hS i))
    simpa only [subtourResidual_pull, g, image_union] using hq
  symm U hU i j := by
    unfold SAPrismGauge.pullMoment
    rw [image_insert, image_insert]
    exact h.symm _ (image_budget e hU) (e i) (e j)
  diag U hU i := by
    unfold SAPrismGauge.pullMoment
    rw [image_insert]
    exact h.diag _ (image_budget e hU) (e i)
  row_sum U hU i := by
    unfold SAPrismGauge.pullMoment
    simp_rw [image_insert]
    calc
      (∑ x : V, m (insert ((e.prodCongr e) (i, x)) (U.image (e.prodCongr e)))) =
          ∑ x : V, m (insert (e i, e x) (U.image (e.prodCongr e))) := by rfl
      _ = ∑ w : W, m (insert (e i, w) (U.image (e.prodCongr e))) :=
        e.sum_comp (fun w => m (insert (e i, w) (U.image (e.prodCongr e))))
      _ = _ := h.row_sum _ (image_budget e hU) (e i)

/-- The relabeled singleton projection is a feasible fractional tour. -/
theorem projection_feasible_comap {d : ℕ} (e : V ≃ W)
    {m : Finset (W × W) → ℝ} (h : SubtourSOS d m) :
    feasible 1 (fun u v => SAPrismGauge.pullMoment e m {(u, v)}) := by
  have hM := subtourSOS_comap e h
  have hf := feasible_eval hM ∅ [] (by simp)
  simpa [LiteralLifting.eval, hM.norm] using hf

omit [LinearOrder V] in
/-- Relabeling preserves the objective when the cost table is pulled back. -/
theorem objective_comap (e : V ≃ W) (c : W → W → ℝ)
    (m : Finset (W × W) → ℝ) :
    FractionalCuts.objective (fun u v => c (e u) (e v))
        (fun u v => SAPrismGauge.pullMoment e m {(u, v)}) =
      FractionalCuts.objective c (fun u v => m {(u, v)}) := by
  have h := SAPrismGauge.objective_comap e c (fun u v => m {(u, v)})
  simpa only [StandardSA.objective, FractionalCuts.objective,
    SAPrismGauge.pullMoment_singleton] using h

/-- A nonloop vertex-potential shift adds two times the total potential after relabeling. -/
theorem objective_comap_gauge {d : ℕ} (e : V ≃ W)
    {m : Finset (W × W) → ℝ} (h : SubtourSOS d m)
    (c : W → W → ℝ) (c' : V → V → ℝ) (p : V → ℝ)
    (hcost : ∀ u v, u ≠ v → c' u v = c (e u) (e v) + p u + p v) :
    FractionalCuts.objective c'
        (fun u v => SAPrismGauge.pullMoment e m {(u, v)}) =
      FractionalCuts.objective c (fun u v => m {(u, v)}) + 2 * ∑ u, p u := by
  let M := SAPrismGauge.pullMoment e m
  have hM : SubtourSOS d M := subtourSOS_comap e h
  have hfeas := feasible_eval hM ∅ [] (by simp)
  have hfeas' : feasible 1 (fun u v => M {(u, v)}) := by
    simpa [LiteralLifting.eval, hM.norm] using hfeas
  have hg := SAPrismGauge.objective_gauge hfeas'.toSubtourFeasible p hcost
  have hg' : FractionalCuts.objective c' (fun u v => M {(u, v)}) =
      FractionalCuts.objective (fun u v => c (e u) (e v)) (fun u v => M {(u, v)}) +
        2 * ∑ u, p u := by
    simpa only [StandardSA.objective, FractionalCuts.objective] using hg
  rw [show (fun u v => SAPrismGauge.pullMoment e m {(u, v)}) =
    (fun u v => M {(u, v)}) from rfl, hg', objective_comap e c m]

#print axioms subtourSOS_comap
#print axioms projection_feasible_comap
#print axioms objective_comap
#print axioms objective_comap_gauge

end

end SquareRelabel
