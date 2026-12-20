import RankSection
import ExtremeDirection

/-!
# Zero directions at extreme points of a rank section

A direction `d` at an extreme point `x` of `rankSection` is zero if `d` is
zero on all active rows.
For small real steps `t`, the point `x + t • d` stays in `rankSection`.
Then `FractionalCuts.extreme_direction_zero` gives `d = 0`.
-/

namespace RailBridge

open Finset

private lemma eventually_le_add_mul {a b c : ℝ} (h : c ≤ a) (heq : c = a → b = 0) :
    ∀ᶠ t : ℝ in nhds 0, c ≤ a + t * b := by
  rcases eq_or_lt_of_le h with hca | hlt
  · exact Filter.Eventually.of_forall fun t => by simp [heq hca, hca]
  · have hc : ContinuousAt (fun t : ℝ => a + t * b) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact (hc.eventually (eventually_gt_nhds (by simpa using hlt))).mono fun _ ht => ht.le

/-- At an extreme point, only the zero direction preserves all active constraints. -/
theorem rank_direction_zero {E J : Type} [Fintype E] [DecidableEq J]
    {r : Finset E → ℕ} {g : E → J} {m : J → ℕ} {x : E → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (rankSection r g m)) (d : E → ℝ)
    (hd : ∀ i, x i = 0 ∨ x i = 1 → d i = 0)
    (hg : ∀ j, (∑ i ∈ univ.filter (fun i => g i = j), d i) = 0)
    (ht : ∀ P, (r P : ℝ) = ∑ i ∈ P, x i → (∑ i ∈ P, d i) = 0) : d = 0 := by
  classical
  have hmem : x ∈ rankSection r g m := hx.1
  have hbox : ∀ᶠ t : ℝ in nhds 0, ∀ i : E, 0 ≤ (x + t • d) i ∧ (x + t • d) i ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    have hlo : ∀ᶠ t : ℝ in nhds 0, 0 ≤ x i + t * d i :=
      eventually_le_add_mul (hmem.1 i).1 fun h0 => hd i (Or.inl h0.symm)
    have hhi : ∀ᶠ t : ℝ in nhds 0, x i + t * d i ≤ 1 := by
      have hneg : ∀ᶠ t : ℝ in nhds 0, (-1 : ℝ) ≤ -x i + t * (-d i) :=
        eventually_le_add_mul (neg_le_neg (hmem.1 i).2) fun h1 => by
          rw [hd i (Or.inr (neg_inj.mp h1.symm)), neg_zero]
      exact hneg.mono fun t ht => neg_le_neg_iff.mp (by rw [neg_add, ← mul_neg]; exact ht)
    filter_upwards [hlo, hhi] with t h0 h1
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using And.intro h0 h1
  have hrank : ∀ᶠ t : ℝ in nhds 0, ∀ P : Finset E, (r P : ℝ) ≤ ∑ i ∈ P, (x + t • d) i := by
    rw [Filter.eventually_all]
    intro P
    have hP : ∀ᶠ t : ℝ in nhds 0, (r P : ℝ) ≤ (∑ i ∈ P, x i) + t * ∑ i ∈ P, d i :=
      eventually_le_add_mul (hmem.2.2 P) (ht P)
    refine hP.mono fun t hPt => ?_
    have hsum : ∑ i ∈ P, (x + t • d) i = (∑ i ∈ P, x i) + t * ∑ i ∈ P, d i := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
    rw [hsum]
    exact hPt
  have hnear : ∀ᶠ t : ℝ in nhds 0, x + t • d ∈ rankSection r g m := by
    filter_upwards [hbox, hrank] with t hbt hrt
    refine ⟨hbt, ?_, hrt⟩
    intro j
    have hsum :
        ∑ i ∈ univ.filter (fun i => g i = j), (x + t • d) i =
          (∑ i ∈ univ.filter (fun i => g i = j), x i) +
            t * ∑ i ∈ univ.filter (fun i => g i = j), d i := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
    rw [hsum, hmem.2.1 j, hg j, mul_zero, add_zero]
  exact FractionalCuts.extreme_direction_zero hx hnear

#print axioms rank_direction_zero

end RailBridge
