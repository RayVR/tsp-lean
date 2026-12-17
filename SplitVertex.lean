import SpliceMetric
import SpliceVertex
import RelabelPoint

namespace OddMatching

open Finset FractionalCuts HalfCuts HalfCuts.SpliceBounds
noncomputable section

theorem split_vertex {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (v : V) :
    ∃ x' : Option V → Option V → ℝ, SubtourFeasible x' ∧
      x' none (some v) = 1 ∧
      (∀ c : V → V → ℝ, (∀ i, c i i = 0) → (∀ i j, c i j = c j i) →
        objective (fun a b => c (a.getD v) (b.getD v)) x' = objective c x) ∧
      ∀ a b, a ≠ v → b ≠ v → x' (some a) (some b) = x a b := by
  let A := {a : V // a ≠ v}
  let e : Option A ≃ V := Equiv.optionSubtypeNe v
  let xa : Option A → Option A → ℝ := fun a b => x (e a) (e b)
  have hxa : SubtourFeasible xa := subtourFeasible_relabel e hx
  have ht : TSPRealTours.IsTour (none : Option Bool) [some true, some false] := by
    unfold TSPRealTours.IsTour
    decide
  obtain ⟨y, hy, _, _⟩ := CutObjectives.tour_point ht
  let z : A ⊕ Bool → A ⊕ Bool → ℝ := splice xa y
  have hz : SubtourFeasible z := splice_feasible hxa hy
  let d := dupEquiv v
  let x' : Option V → Option V → ℝ := fun a b => z (d a) (d b)
  have hx' : SubtourFeasible x' := subtourFeasible_relabel d hz
  have hyedge : y (some true) (some false) = 1 := by
    have h0 := hy.row_sum none
    have h1 := hy.row_sum (some true)
    have h2 := hy.row_sum (some false)
    have hs := hy.symm (some true) (some false)
    simp only [Fintype.sum_option, Fintype.sum_bool, hy.diag_zero, zero_add,
      add_zero, hy.symm] at h0 h1 h2
    linarith
  refine ⟨x', hx', ?_, ?_, ?_⟩
  · change z (d none) (d (some v)) = 1
    simpa [z, d, dupEquiv, Equiv.optionSubtypeNe_symm_self,
      Equiv.sumAssoc] using hyedge
  · intro c hc0 hcsymm
    let ca : Option A → Option A → ℝ := fun a b => c (e a) (e b)
    let zero : Option Bool → Option Bool → ℝ := fun _ _ => 0
    have hca (a b : Option A) : ca a b = ca b a := hcsymm _ _
    have hca0 (a : Option A) : ca a a = 0 := hc0 _
    have hzero (a b : Option Bool) : zero a b = zero b a := rfl
    have hzero0 (a : Option Bool) : zero a a = 0 := rfl
    have hcost (a b : Option V) :
        spliceCost ca zero (d a) (d b) = c (a.getD v) (b.getD v) := by
      simp only [spliceCost, ca, zero, add_zero]
      change c ((Equiv.optionSubtypeNe v) (leftMap (dupEquiv v a)))
          ((Equiv.optionSubtypeNe v) (leftMap (dupEquiv v b))) = _
      rw [dup_map, dup_map]
    calc
      objective (fun a b => c (a.getD v) (b.getD v)) x' =
          objective (spliceCost ca zero) z := by
        rw [← HalfCuts.objective_relabel d]
        congr 1
        funext a b
        exact (hcost a b).symm
      _ = objective ca xa + objective zero y :=
        splice_cost_value hxa hy ca zero hca hzero hca0 hzero0
      _ = objective c x := by
        simp only [zero, objective, zero_mul, sum_const_zero, mul_zero, add_zero]
        exact HalfCuts.objective_relabel e c x
  · intro a b ha hb
    change z (d (some a)) (d (some b)) = x a b
    have hda : d (some a) = Sum.inl ⟨a, ha⟩ := by
      simp [d, dupEquiv, ha, Equiv.optionSubtypeNe_symm_of_ne, Equiv.sumAssoc]
    have hdb : d (some b) = Sum.inl ⟨b, hb⟩ := by
      simp [d, dupEquiv, hb, Equiv.optionSubtypeNe_symm_of_ne, Equiv.sumAssoc]
    rw [hda, hdb]
    change xa (some ⟨a, ha⟩) (some ⟨b, hb⟩) = x a b
    rfl

#print axioms split_vertex

end
end OddMatching
