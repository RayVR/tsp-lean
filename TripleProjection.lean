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

/-- The projection preserves all symmetric triple weights. -/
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
  have hz (i j : V) : T i i j = 0 := h.1.zero_of_used ((h.2 i i).trans (hx.diag_zero i)) j
  have hr (i : V) : ∑ j, used T i j = 2 := by simp_rw [h.2,hx.row_sum]
  have hc (i : V) : ∑ j, used T j i = 2 := by simp_rw [h.2,fun j => hx.symm j i,hx.row_sum]
  refine ⟨_,oriented_triple_weights h.1.nonneg h.1.symm h.1.diag hz hr hc ?_,?_⟩
  · intro S hs ht
    exact sub_nonpos.mp (hd S (mem_filter.mpr ⟨mem_univ _,hs,ht⟩))
  · intro c cs ct
    have he : used (symmetrizeTurns T) = mix x T (1/3) := by
      funext i j
      rw [used_symmetrizeTurns h.1.symm, h.2, h.2, hx.symm j i, mix]
      ring
    rw [he,show (4:ℝ)/3 = 1 + 1/3 by norm_num]
    exact (h.loss_bounds hx hd).1.mix_cost (by norm_num) c cs ct

#print axioms triple_projection
end
end FractionalCuts
