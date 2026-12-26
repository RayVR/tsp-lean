import TenCutMarks
import QuarticWide

/-!
# Twelve tours with ten-edge cuts

Split all prescribed pairs at once. For each factor, place two units
of the partition allowance on each minimal shore of a missed ten-edge
cut. The connector theorem spends each edge at most once.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] {g : E → V × V} {z : V → Bool}

/-- The same twelve tours work for all symmetric costs with the triangle inequality. -/
theorem ten_cut_tours (r : V) (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hcount : FewMatchingShores g z) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ l : Fin 6 × Bool → List V, (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, pathCost c r (l a) r) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have hall : Connected g univ := by
    intro f hf u v
    by_contra h
    have hb := hg.cuts f ⟨u,v,h⟩
    simp [boundary,jump,fun e => hf e (mem_univ _)] at hb
  obtain ⟨T,hu,ha,hs⟩ := split_cuts hg hw hz
  choose M hM hmeet using fun b => marks hg hw hz (ha b) (hs b) hcount
  let a (b : Bool) (v : V) : ℕ := if v ∈ M b then 2 else 0
  have htotal (b) : ∑ v, a b v ≤ 12 := by
    have : ∑ v, a b v = (M b).card * 2 := by
      simp [a,← sum_filter,filter_mem_eq_inter]
    have := hM b
    omega
  have hpart := partition_of_avoided_cuts (g := g) (k := 12) (by decide) hu a htotal (by
    intro b f hf ht
    rw [show (univ.filter fun e => f (g e).1 ≠ f (g e).2).card = boundary g f by
      simp [boundary,jump,card_filter,ite_not]]
    by_cases hb : boundary g f < 12
    · have h10 := (missed_size hz hg hw (ha b) ht hf hb).1
      obtain ⟨v,hv,hm⟩ := hmeet b f hf ht h10
      have hone : 2 ≤ ∑ w ∈ side f true, a b w := by
        simpa [a,hm] using (single_le_sum (f := a b) (fun _ _ => Nat.zero_le _) hv)
      unfold side at hone
      omega
    · omega)
  have hp : PartitionBounds (fun _ : Unit × Bool => g) (fun i => T i.2)
      (fun _ => 1) (fun _ => 1 / 6) := by norm_num at hpart ⊢; exact hpart
  exact ⟨hg.feasible hl,twelve_tours r hall hu
    (fun b => evenState_of_deg_two (regular_two hl (ha b))) hp⟩

#print axioms ten_cut_tours

end
end RailBridge.Paired.Ten
