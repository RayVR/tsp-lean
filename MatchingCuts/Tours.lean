import MatchingCuts.Boundary

/-!
# Twelve tours across arbitrary ten-edge cuts with distinct endpoints

The two factors meet all large cuts of size ten. At a chosen
cut the construction realizes at least 246 of the 252 possible
sets of incoming edges.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

open TSPRealTours FractionalCuts

/-- The same direction prescription gives a pair of factors that
meets every major cut, also those that cross the chosen cut. -/
theorem matching_responses (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C) :
    ∃ L : Finset (Finset E), 246 ≤ L.card ∧ ∀ T ∈ L, T ⊆ border g C ∧ T.card = 5 ∧
      ∃ f : E → Bool, Responds g z C T f ∧ (∀ v b, (color f b ∩ star g v).card = 2) ∧
        ∀ X, Major g X → ∀ b, ∃ e ∈ border g X, f e = b := by
  obtain ⟨L,hl,h⟩ := joint_choices hz hw hm hc
  refine ⟨L,hl,fun T ht => ?_⟩
  obtain ⟨ha,hb⟩ := h T ht
  exact ⟨ha.1.1,ha.1.2.1,prescribed_factors hg hz hw hm hc ha hb⟩

variable [Nontrivial V]

/-- No bound on the number of cuts. No nesting hypothesis.
One common list works for all symmetric metrics. -/
theorem matching_tours (o : V) (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ l : Fin 6 × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, pathCost c o (l a) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  by_cases h : ∃ C, Major g C
  · obtain ⟨C,hc⟩ := h
    obtain ⟨L,hl,hL⟩ := matching_responses hg hz hw hm hc
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨_,_,a,_,ha,hs⟩ := hL T ht
    have he (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
    have hu (e) : ∃! b, e ∈ color a b :=
      ⟨_,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun _ h => (mem_filter.mp h).2.symm⟩
    refine ⟨hg.feasible he,wide_factor_tours o hu
      (fun b => evenState_of_deg_two (regular_two he (fun v => ha v b))) ?_⟩
    intro b f hf h'
    by_contra! hm'
    obtain ⟨hb,hsize⟩ := missed_size hz hg hw (fun v => ha v b) h' hf hm'
    obtain ⟨e,he,hb'⟩ := hs _ (large_side hsize hb true).major b
    exact mem_border.mp he (by simp [side,h' e (mem_filter.mpr ⟨mem_univ _,hb'⟩)])
  exact nested_tours (r := o) o hg hz hw (fun A _ ha => (h ⟨A,ha.major⟩).elim)

#print axioms matching_responses
#print axioms matching_tours

end
end RailBridge.Paired.Ten
