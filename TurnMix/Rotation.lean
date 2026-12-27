import TurnMix.Bipartite
import EulerChangeBound
import RailMatchingWalk
import MarkedSplitCover

/-!
# Exact quotas for every choice of the cyclic orders

Each visit specifies a pair of edges. The list attains the exact quota
at each vertex and saves one use per 1200 rows on every edge.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture Subdivision Subdivision.LineCore Chords
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {z : I → Bool}
open scoped Classical

theorem split_of_turns (hR : ∀ p, p.1 ≠ (R p).1)
    {m : ℕ} {f : Fin (3*(800*m)) → I × Bool → ℕ}
    (he : ∀ j v, Even (∑ e ∈ star (edge R) v, f j e))
    (hc : ∀ j, Connected (edge R) (univ.filter fun e => 0 < f j e))
    (hu : ∀ j e, f j e ≤ 2) (hb : ∀ e, (∑ j, f j e) ≤ 1598*m)
    (ht : ∀ v, (univ.filter fun j =>
      Odd (f j (v,false) + f j (R.symm (v,false)))).card = 1600*m) :
    SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2*(800*m)) ∧
      ∀ e, (∑ j, f j e) ≤ 1598*m := by
  refine ⟨⟨fun j i => ?_,fun i => ?_,hc,hu,fun p => ?_⟩,fun i => ?_,hb⟩
  · rw [← rotation_star hR]
    exact he j i
  · simp_rw [side_sum_symm hR]
    rw [ht i]
    omega
  · exact (hb p).trans (by omega)
  rw [portTotal_eq hR]
  simp_rw [side_sum_symm hR]
  rw [ht i]
  omega

/-- The rotation can have any number of circuits. -/
theorem exact_rotation (hn : 4 ≤ Fintype.card I) (hz : ∀ p, z p.1 ≠ z (R p).1)
    (hw : Ten.CutBound (edge R)) :
    let m := (allCycles (edge R)).card * Fintype.card (Coloring (edge R))
    0 < m ∧ ∃ f : Fin (3*(800*m)) → I × Bool → ℕ,
      SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2*(800*m)) ∧
      ∀ e, (∑ j, f j e) ≤ 1598*m := by
  have hR : ∀ p, p.1 ≠ (R p).1 := fun p h => hz p (congrArg z h)
  have hg : Quartic (edge R) := by
    refine ⟨fun v => ?_,fun f hf => hw f 1 le_rfl (by decide) ?_⟩
    · unfold edge
      rw [rotation_star hR]
      exact (LineCore.split hR v).2.2.2.2
    obtain ⟨u,v,h⟩ := hf
    intro b
    apply card_pos.mpr
    rcases (show ∀ x y w : Bool, x ≠ y → x = w ∨ y = w by decide) _ _ b h with hu|hv
    · exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨hm,f,he,hc,hu,hb,ht⟩ := bipartite_turn_walks hn hg hz hw
    (fun v => (v,false)) (fun v => R.symm (v,false)) (rotation_pair hR)
  exact ⟨hm,f,split_of_turns hR he hc hu hb ht⟩

#print axioms exact_rotation

end
end RailBridge.FactorSwap
