import GapIntegral
import LevelParity
import StepBound

/-!
# Validity of the path inequalities

Each horizontal cut has an even weight. An odd number of columns
gives one more unit for each cut with no missing step.
The column cuts give a bound on all the missing steps.
-/

namespace FractionalCuts
open Finset CutObjectives MeasureTheory
noncomputable section

namespace PathConfiguration
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nontrivial I]
variable {x : V → V → ℝ} {B : I → Finset (Finset V)} {p : I → ℕ} {z : V → ℝ}

omit [Nontrivial I] in
private theorem integrated_parity (h : PathConfiguration B p z) (hx : SubtourFeasible x)
    (he : ∀ S : Finset V, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ))
    (ho : Odd (Fintype.card I)) :
    (Fintype.card I : ℝ) + 1 ≤ objective (fun a b => |z a - z b|) x +
      2 * ∑ i, ((gapSteps x z (covered (B i)) (p i)).card : ℝ) / p i := by
  let M := fun i => gapSteps x z (covered (B i)) (p i)
  let G := fun i => gapWeight (p i) (M i)
  have hc : IntegrableOn (fun _ => (Fintype.card I : ℝ) + 1) (Set.Ico (0 : ℝ) 1) :=
    integrableOn_const.2 (.inr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
  obtain ⟨hi,hv⟩ := height_integral x hx.symm z h.height_interval
  have hg (i : I) (_ : i ∈ univ) : IntegrableOn (G i) (Set.Ico (0 : ℝ) 1) :=
    (gap_integral _ (h.positive i) _).1
  have hs : IntegrableOn (fun t => ∑ i, G i t) (Set.Ico (0 : ℝ) 1) :=
    integrable_finset_sum univ hg
  have hb := setIntegral_mono_on hc (hi.add (hs.const_mul 2)) measurableSet_Ico
    (h.level_parity hx he ho)
  simp only [Pi.add_apply] at hb
  rw [setIntegral_const,Measure.real_def,Real.volume_Ico,integral_add hi (hs.const_mul 2),
    hv,integral_const_mul,integral_finset_sum univ hg] at hb
  have hv' (i : I) : (∫ t in Set.Ico (0 : ℝ) 1, G i t) = ((M i).card : ℝ) / p i :=
    (gap_integral _ (h.positive i) _).2
  simpa only [hv',sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] using hb

/-- Even cut weights imply all path inequalities. -/
theorem valid (h : PathConfiguration B p z) (hx : SubtourFeasible x)
    (he : ∀ S : Finset V, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ))
    (ho : Odd (Fintype.card I)) :
    1 + pathBase p ≤ objective (pathPrice B (fun i => 1/(p i : ℝ)) z) x := by
  have hb := h.integrated_parity hx he ho
  have hc (i : I) (_ : i ∈ univ) :
      2 * (((gapSteps x z (covered (B i)) (p i)).card : ℝ) / p i) + 2 / (p i : ℝ) ≤
      1 / (p i : ℝ) * cutWeight x (covered (B i)) := by
    have hp : 0 < (p i : ℝ) := Nat.cast_pos.mpr (h.positive i)
    field_simp
    rw [div_le_div_iff_of_pos_right hp]
    linarith [h.step_bound hx i]
  have hs := sum_le_sum hc
  rw [sum_add_distrib,← mul_sum] at hs
  unfold pathPrice pathBase
  rw [objective_add,objective_sum,sum_add_distrib]
  simp only [objective_mul,objective_delta hx.symm,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith

theorem valid_tour [Nontrivial V] (h : PathConfiguration B p z)
    (ho : Odd (Fintype.card I)) {r : V} {l : List V} (ht : TSPRealTours.IsTour r l) :
    1 + pathBase p ≤
      TSPRealTours.pathCost (pathPrice B (fun i => 1/(p i : ℝ)) z) r l r := by
  obtain ⟨x,hx,hcuts,hcost⟩ := tour_point ht
  have he : ∀ S, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ) := by
    intro S
    refine ⟨SelectedCutTours.up (fun v => decide (v ∈ S)) r l r, ?_⟩
    rw [hcuts S,SelectedCutTours.closed_crossing]
    norm_cast
  rw [← hcost]
  · exact h.valid hx he ho
  · intro a b
    simp only [pathPrice,abs_sub_comm (z a) (z b),delta_symm _ a b]

#print axioms valid
#print axioms valid_tour

end PathConfiguration
end
end FractionalCuts
