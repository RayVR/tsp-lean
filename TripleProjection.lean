import TripleWeights

/-!
# Projection onto symmetric triple weights

Replace each two-edge turn by the mean of its three choices of center.
The sum on a pair of vertices is the new fractional edge weight.
One projection gives a cost bound for each symmetric metric.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V]

/-- The projection leaves all symmetric triple weights fixed. -/
theorem TripleWeights.fixed {U : V → V → V → ℝ} (hu : TripleWeights U) (r : ℝ) :
    mix (used U) U r = used U := by
  funext a b
  rw [mix,hu.joined_eq]
  ring

/-- One symmetric tensor has the cost bound for all metrics on the same set. -/
theorem triple_projection [DecidableEq V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    ∃ U, TripleWeights U ∧ ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      (∀ a b d, c a d ≤ c a b + c b d) →
        objective c (used U) ≤ 4/3 * objective c x := by
  obtain ⟨T,h,hd⟩ := balanced_pairs hx hn
  obtain ⟨hp,ha,hc,h0,he,hm⟩ := h.symmetric_triples hx
  have hf := (h.loss_bounds hx hd).1
  refine ⟨symmetrizeTurns T,⟨hp,ha,hc,h0,?_,?_⟩,?_⟩
  · intro v
    rw [he]
    exact (hf.mix_feasible hx (by norm_num : (0:ℝ) ≤ 1/3) le_rfl).row_sum v
  · intro S hs ht
    rw [hm]
    exact sub_nonpos.mp (hd S (mem_filter.mpr ⟨mem_univ _,hs,ht⟩))
  · intro c cs ct
    rw [he,show (4:ℝ)/3 = 1 + 1/3 by norm_num]
    exact hf.mix_cost (by norm_num) c cs ct

#print axioms triple_projection
end
end FractionalCuts
