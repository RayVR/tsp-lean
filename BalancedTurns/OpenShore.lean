import BalancedTurns.Degree

/-!
# The repair law on one shore of a balanced cut

The completion must satisfy the cut bounds and the girth condition.
Its bipartition follows from that of the original graph.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

/-- Conditions on one of the two ways to close a shore. -/
structure GoodClosure (g : E → V × V) (S : Finset V) (r : S) (a b c d : E) : Prop where
  cuts : Ten.CutBound (closeLinks g S r a b c d)
  girth : Girth (trim (closeLinks g S r a b c d)) 8

omit [Fintype V] in
theorem FourLinks.parts (h : FourLinks g S a b c d) (r : S)
    (hz : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2)
    (ha : z (pin g S a) ≠ z (pin g S c)) (hb : z (pin g S b) ≠ z (pin g S d))
    (e : E) (he : (closeLinks g S r a b c d e).1 ≠ (closeLinks g S r a b c d e).2) :
    z (closeLinks g S r a b c d e).1.val ≠ z (closeLinks g S r a b c d e).2.val := by
  have hf (i) (hi : i ∈ border g S) := linkEnd_val r hi
  by_cases hl : e = a
  · subst e
    rw [closeLinks,if_pos rfl]
    exact (show z (linkEnd g S r a).val ≠ z (linkEnd g S r c).val by
      rw [hf a (by simp [h.cut]),hf c (by simp [h.cut])]; exact ha)
  by_cases hr : e = b
  · subst e
    rw [closeLinks,if_neg hl,if_pos rfl]
    exact (show z (linkEnd g S r b).val ≠ z (linkEnd g S r d).val by
      rw [hf b (by simp [h.cut]),hf d (by simp [h.cut])]; exact hb)
  by_cases hu : (g e).1 ∈ S <;> by_cases hv : (g e).2 ∈ S <;>
    simp [closeLinks,hl,hr,Paired.interior,sideGraph,sideVertex,hu,hv,Subtype.ext_iff] at he ⊢
  exact hz e he

omit [Fintype V] in
theorem FourLinks.opening (h : FourLinks g S a b c d) (hg : Quartic g)
    (hs : Quartic (sideGraph g S)) (r : S)
    (hz : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2)
    (ha : z (pin g S a) ≠ z (pin g S c)) (hb : z (pin g S b) ≠ z (pin g S d))
    (ht : GoodClosure g S r a b c d)
    (hx : ∀ v, (X ∩ star g v).card = 2)
    (hu : a ∈ X ↔ c ∈ X) (hv : b ∈ X ↔ d ∈ X) :
    PairOpening (closeLinks g S r a b c d) X a b (interior (sideGraph g S) r) := by
  letI : Nonempty S := ⟨r⟩
  obtain ⟨hab,hac,_,_,hbd,_⟩ := h.ne
  refine pair_opening (h.quartic hg r ht.cuts) ht.cuts (z := fun v => z v.val)
    (h.parts r hz ha hb) ht.girth (h.two hx hu hv r) hab ?_ ?_ (h.three hg r)
    (interior_connected hs r) ?_
  · simpa only [closeLinks,if_true] using
      h.live r (by simp [h.cut]) (by simp [h.cut]) hac
  · simpa only [closeLinks,if_neg hab.symm,if_true] using
      h.live r (by simp [h.cut]) (by simp [h.cut]) hbd
  intro e he hf
  simp [closeLinks,he,hf]

#print axioms FourLinks.opening


end
end RailBridge.FactorSwap
