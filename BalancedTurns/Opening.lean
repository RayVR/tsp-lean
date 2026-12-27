import BalancedTurns.Expose
import TurnJoins.Trim

/-!
# The internal budget on the original edge names

Keep a name for each deleted edge. A loop in the interior graph
represents that name. Turn counts use the graph before deletion.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

variable {h : E → V × V}

/-- The same sample controls internal repairs and the comparison
of the two temporary edges. -/
def PairOpening (g : E → V × V) (X : Finset E) (a b : E) (h : E → V × V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (m : ℕ) (x : J → E → Bool), TurnList g X m x ∧
    (∑ j, jump (x j a) (x j b)) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m ∧
    ∀ P, (∑ j, pairCost h (x j) P) ≤ 199*m*P.card

private theorem interior_cost [Nonempty V] (hg : Quartic g) (hh : Connected h univ)
    (hl : ∀ e, e ≠ a → e ≠ b → h e = g e)
    (ha : (g a).1 ≠ (g a).2) (hb : (g b).1 ≠ (g b).2) (y : live g → Bool) (P : Finset E) :
    pairCost h (extendEdges g y) P ≤ openCost (trim g) y {⟨a,ha⟩,⟨b,hb⟩}
      (P.subtype fun e => (g e).1 ≠ (g e).2) := by
  refine sum_le_sum fun d _ => ?_
  obtain ⟨f,hf,he⟩ := repair_rank_labels hh (color (extendEdges g y) d) P
  rw [← he]
  apply labels_le_repair_rank (connected_of_four_cuts (trim_quartic hg).cuts)
  intro e ht
  have hs : (e : E) ≠ a ∧ (e : E) ≠ b := by
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton,not_or] at ht
    exact ⟨fun h => ht.elim (fun q => q.2.1 (Subtype.ext h)) (fun q => q.2.1 (Subtype.ext h)),
      fun h => ht.elim (fun q => q.2.2 (Subtype.ext h)) (fun q => q.2.2 (Subtype.ext h))⟩
  rw [← hl _ hs.1 hs.2]
  apply hf
  exact ht.imp (fun q => by simpa [color,extendEdges,e.property] using (mem_sdiff.mp q).1)
    (fun q k => q (mem_union_left _ (mem_subtype.mpr k)))

theorem pair_opening [Nonempty V] (hg : Quartic g) (hw : Ten.CutBound g)
    {z : V → Bool} (hz : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2)
    (hG : Girth (trim g) 8) (hx : ∀ v, (X ∩ star g v).card = 2)
    (hab : a ≠ b) (ha : (g a).1 ≠ (g a).2) (hb : (g b).1 ≠ (g b).2)
    (hs : ∀ v, 3 ≤ (star g v \ {a,b}).card)
    (hh : Connected h univ) (hl : ∀ e, e ≠ a → e ≠ b → h e = g e) :
    PairOpening g X a b h := by
  let u : live g := ⟨a,ha⟩
  let v : live g := ⟨b,hb⟩
  have hn : u ≠ v := fun h => hab (congrArg Subtype.val h)
  have hs' (w) : 3 ≤ (star (trim g) w \ {u,v}).card := by
    have he : star g w \ {a,b} ⊆ (star (trim g) w \ {u,v}).image Subtype.val := by
      intro e he
      simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at he
      let e' : live g := ⟨e,nonloop_of_mem_star he.1⟩
      refine mem_image.mpr ⟨e',mem_sdiff.mpr ⟨(live_star _ _).mpr he.1,?_⟩,rfl⟩
      simpa [u,v,e',Subtype.ext_iff] using (not_or.mpr he.2)
    exact (hs w).trans ((card_le_card he).trans card_image_le)
  obtain ⟨J,_,x,ht,he,hp⟩ := bipartite_exposed_pair (trim_quartic hg) (trim_cut hw)
    (z := z) (fun e => hz _ e.property) hG (trim_two hx) hn hs'
  refine ⟨J,inferInstance,_,_,ht.extend,?_,?_⟩
  · simpa [extendEdges,ha,hb,u,v] using he
  intro P
  have ht' : (P.subtype fun e => (g e).1 ≠ (g e).2).card ≤ P.card :=
    card_le_card_of_injOn Subtype.val (fun _ h => mem_subtype.mp h) Subtype.val_injective.injOn
  exact (sum_le_sum fun j _ => interior_cost hg hh hl ha hb (x j) P).trans
    ((hp _).trans (Nat.mul_le_mul_left _ ht'))

#print axioms pair_opening


end
end RailBridge.FactorSwap
