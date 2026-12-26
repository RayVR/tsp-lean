import TenCutFactors
import QuarticWide

/-!
# Twelve tours with a laminar family of large ten-edge cuts

Prescribe no bound on the number of disjoint shores or the depth
of the inclusion tree. One pair of factors meets all the large cuts
below twelve edges.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

open TSPRealTours FractionalCuts

omit [DecidableEq E] in
theorem large_side {f : V → Bool} (hs : ∀ b, 8 ≤ (side f b).card)
    (hb : boundary g f = 10) (b : Bool) : Large g (side f b) := by
  have hc : (side f b)ᶜ = side f (!b) := by
    ext v
    simp only [side,mem_compl,mem_filter,mem_univ,true_and]
    cases f v <;> cases b <;> decide
  refine ⟨hs b,hc.symm ▸ hs (!b),?_⟩
  rw [card_border_boundary,← hb]
  apply sum_congr rfl
  intro e _
  simp only [side,mem_filter,mem_univ,true_and]
  cases f (g e).1 <;> cases f (g e).2 <;> cases b <;> decide

variable [Nontrivial V]

/-- One common list for all symmetric metrics. The reference vertex for
the cut family and the starting city of the tours can differ. -/
theorem nested_tours (o : V) (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hn : Nested g r) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ l : Fin 6 × Bool → List V, (∀ a, IsTour o (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, pathCost c o (l a) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  obtain ⟨S,hu,ha,hs⟩ := nested_factors hg hz hw hn
  refine ⟨hg.feasible hl,wide_factor_tours o hu
    (fun b => evenState_of_deg_two (regular_two hl (ha b))) ?_⟩
  intro b f hf ht
  by_contra! h
  obtain ⟨hb,hsize⟩ := missed_size hz hg hw (ha b) ht hf h
  have hr : r ∉ side f (!f r) := by simp [side]
  obtain ⟨e,he,hb'⟩ := hs b _ (large_side hsize hb _) hr
  exact mem_border.mp he (by simp [side,ht e hb'])

#print axioms nested_tours

end
end RailBridge.Paired.Ten
