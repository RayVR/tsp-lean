import MetricCrowns
import CrownFeasible
import CrownValue
import ValidCrowns

/-!
# The sharp strength of metric crown inequalities

The crown metric on 4k cities attains the bound for the full class
of crown inequalities with a minimum of 4k cells.
-/

namespace Crown
open FractionalCuts
variable {k : ℕ}

private theorem lower {y : Cell k → Cell k → ℝ} (hy : Strengthened k y) :
    target k ≤ objective price y :=
  hy.2 k le_rfl id Function.surjective_id

theorem metric_crowns_sharp (hk : 2 ≤ k) :
    let c := price (k := k)
    IsLPOptimum c point ∧ objective c point = base k ∧
    IsLeast {p : ℝ | ∃ y, Strengthened k y ∧ objective c y = p} (target k) := by
  have hx := feasible hk
  have he := point_value hx
  have hs := (price_metric hk).2.2
  have hp : 0 < 1 + rate k := by linarith [rate_pos hk]
  refine ⟨⟨hx,?_⟩,he,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,hcost⟩ := metric_crowns hk hs.1 hs.2 hz
    rw [he]
    apply le_of_mul_le_mul_left _ hp
    rw [rate_exact hk]
    exact (lower hy).trans hcost
  · obtain ⟨y,hy,hcost⟩ := metric_crowns hk hs.1 hs.2 hx
    rw [he,rate_exact hk] at hcost
    exact ⟨y,hy,le_antisymm hcost (lower hy)⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact lower hy

/-- At eight cities the two minima are 20 and 22. -/
theorem crown_eight :
    let c := price (k := 2)
    IsLPOptimum c point ∧ objective c point = 20 ∧
    IsLeast {p : ℝ | ∃ y, Strengthened 2 y ∧ objective c y = p} 22 := by
  simpa only [show base 2 = 20 by norm_num [base], show target 2 = 22 by norm_num [target]]
    using metric_crowns_sharp (k := 2) le_rfl

#print axioms metric_crowns_sharp
#print axioms crown_eight
end Crown
