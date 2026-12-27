import TurnMix.Rows
import BipartiteMarks
import TenCutSizes

/-!
# A prescribed turn at each vertex

Split the four incident edges into the prescribed pair and its complement.
Use a matching on the split bipartite graph to find the specified factor.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

/-- The cut sizes and a bipartition suffice. The multiplier is independent
of the prescribed pairs. The same list works at all vertices. -/
theorem bipartite_turn_walks (hn : 4 ≤ Fintype.card V) (hg : Quartic g)
    {z : V → Bool} (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hw : Ten.CutBound g)
    (a b : V → E) (hp : ∀ v, a v ∈ star g v ∧ b v ∈ star g v ∧ a v ≠ b v) :
    let m := (allCycles g).card * Fintype.card (Coloring g)
    0 < m ∧ ∃ f : Fin (3*(800*m)) → E → ℕ,
      (∀ i v, Even (∑ e ∈ star g v, f i e)) ∧
      (∀ i, Connected g (univ.filter fun e => 0 < f i e)) ∧
      (∀ i e, f i e ≤ 2) ∧ (∀ e, (∑ i, f i e) ≤ 1598*m) ∧
      ∀ v, (univ.filter fun i => Odd (f i (a v) + f i (b v))).card = 1600*m := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y,_,hd,hc⟩ := bipartite_marks hg z hz a b hp
  let X := univ.filter fun e => y e = 0
  have hx : Two g X := by
    apply Ten.regular_two (fun e h => hz e (congrArg z h))
    intro v
    simpa only [X,filter_inter,univ_inter] using hc v 0
  obtain ⟨hm,f,he,hc',hu,hb,ht⟩ :=
    factor_turn_walks hg (OddRing.exists_proper hz hg.degree) hw (bipartite_girth hg hz hw hn) hx
  refine ⟨hm,f,he,hc',hu,hb,fun v => ht v _ _ (hp v).1 (hp v).2.1 ?_⟩
  simp only [X,mem_filter,mem_univ,true_and]
  exact (show ∀ x w : ZMod 2, x ≠ w → ¬ (x = 0 ↔ w = 0) by decide) _ _ (hd v)

#print axioms bipartite_turn_walks

end
end RailBridge.FactorSwap
