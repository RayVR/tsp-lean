import OddEndpointSet
import MatchingEdges
import SubtourSubset
import ParityTour
import BridgeExchange
import CombPieces

/-!
# Metric parity correction from a subtour point

Keep only the odd vertices of a connected edge set.
A perfect matching there costs at most half the initial objective.
Add this matching. Use metric shortcuts on the Euler walk to get a tour.
-/

namespace FractionalCuts

open Finset TSPRealTours RailBridge

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem odd_set_matching {x : W → W → ℝ} (hx : SubtourFeasible x)
    (S : Finset W) (he : Even S.card) (c : W → W → ℝ)
    (cs : ∀ i j, c i j = c j i) (hd : ∀ i j, 0 ≤ c i j)
    (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ (E : Type) (_ : Fintype E) (d : E → W × W),
      (∀ f : W → ZMod 2, (∑ e, (f (d e).1 + f (d e).2)) = ∑ v ∈ S, f v) ∧
      (∑ e, c (d e).1 (d e).2) ≤ objective c x / 2 := by
  by_cases hS : S = ∅
  · subst S
    refine ⟨Empty, inferInstance, Empty.elim, fun f => by simp, ?_⟩
    simpa using div_nonneg (objective_nonneg_of_entries hx hd) (show (0:ℝ) ≤ 2 by norm_num)
  have hs : 2 ≤ S.card := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
    obtain ⟨a,ha⟩ := he
    omega
  obtain ⟨z,hz,hprice⟩ := subtour_on_subset hx S hs
  let b (i j : S) := c i j
  obtain ⟨A,hA,hcost⟩ := cheap_matching_atom
    (OddMatching.of_subtour hz (by simpa using he)) b
  obtain ⟨E,_,a,ha,hb⟩ := OddMatching.atom_as_edges hA
  refine ⟨E,inferInstance,fun e => (↑(a e).1,↑(a e).2),?_,?_⟩
  · intro f
    exact (ha fun v => f v).trans (sum_coe_sort S f)
  · exact (hb b (fun i j => cs i j)).trans_le
      (div_le_div_of_nonneg_right (hcost.trans (hprice c cs ct)) (by norm_num))

/-- Repair a connected edge set at a cost of at most half the subtour objective. -/
theorem metric_parity_tour [Nontrivial W] {x : W → W → ℝ} (hx : SubtourFeasible x)
    (T : Finset (W × W)) (hT : Connected id T) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q s, c p s ≤ c p q + c q s) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (∑ e ∈ T, c e.1 e.2) + objective c x / 2 := by
  classical
  have hd (p q : W) : 0 ≤ c p q := by linarith [ct p q p,cz p,cs p q]
  obtain ⟨S,he,hS⟩ := odd_endpoint_set T
  obtain ⟨E,_,d,hpar,hcost⟩ := odd_set_matching hx S he c cs hd ct
  let ends : (↥T ⊕ E) → W × W := Sum.elim Subtype.val d
  have heven (f : W → ZMod 2) : (∑ e, (f (ends e).1 + f (ends e).2)) = 0 := by
    simp only [Fintype.sum_sum_type, ends, Sum.elim_inl, Sum.elim_inr]
    rw [sum_coe_sort T (fun e => f e.1 + f e.2), hS, hpar]
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  obtain ⟨l,hl,hm⟩ := parity_tour r ends heven
    (fun f hf => hT f fun e h => hf (.inl ⟨e,h⟩))
  refine ⟨l,hl,(hm c cs cz ct).trans ?_⟩
  simp only [Fintype.sum_sum_type, ends, Sum.elim_inl, Sum.elim_inr]
  rw [sum_coe_sort T (fun e => c e.1 e.2)]
  exact add_le_add le_rfl hcost

#print axioms metric_parity_tour

end FractionalCuts
