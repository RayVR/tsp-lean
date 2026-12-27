import BalancedTurns.LinkBudget
import TurnJoins.Splice

/-!
# Four distinct attachment vertices

The order of the links specifies the pairs. The first and third
links share one new edge. The other two share the second edge.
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

/-- A four-edge cut with four distinct ends in the specified shore. -/
structure FourLinks (g : E → V × V) (S : Finset V) (a b c d : E) : Prop where
  cut : border g S = {a,b,c,d}
  size : (border g S).card = 4
  distinct : Set.InjOn (pin g S) (border g S)

omit [Fintype V] in
theorem FourLinks.ne (h : FourLinks g S a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have ht := h.size
  rw [h.cut] at ht
  simp only [card_insert_eq_ite,mem_insert,mem_singleton,card_singleton] at ht
  split_ifs at ht <;> first | contradiction | omega | tauto

omit [Fintype V] in
theorem FourLinks.swap (h : FourLinks g S a b c d) : FourLinks g S a b d c :=
  ⟨by rw [h.cut,pair_comm c d],h.size,h.distinct⟩

omit [Fintype V] [DecidableEq E] in
theorem links_at_root (g : E → V × V) (S : Finset V) :
    star (sideGraph g S) none = border g S := by
  ext e
  rw [root_star,mem_border]
  simp

omit [Fintype V] [DecidableEq E] in
theorem pin_star {w : V} (hw : w ∈ S) (he : e ∈ border g S) :
    pin g S e = w ↔ e ∈ star g w := by
  have ht := mem_border.mp he
  by_cases hl : (g e).1 ∈ S
  · have hne : (g e).2 ≠ w := fun hh => ht (iff_of_true hl (hh.symm ▸ hw))
    simp [pin,hl,Paired.star,hne]
  have hne : (g e).1 ≠ w := fun hh => hl (hh.symm ▸ hw)
  simp [pin,hl,Paired.star,hne]

/-- The new edge name at each of the four ends. -/
def linkName (a b c d e : E) : E := if e = c then a else if e = d then b else e

omit [Fintype V] in
theorem FourLinks.off (h : FourLinks g S a b c d) (he : e ∉ border g S) :
    linkName a b c d e = e := by
  simp only [h.cut,mem_insert,mem_singleton,not_or] at he
  simp [linkName,he.2.2.1,he.2.2.2]

omit [Fintype V] in
theorem FourLinks.on_cut (h : FourLinks g S a b c d) (he : e ∈ border g S) :
    linkName a b c d e = a ∨ linkName a b c d e = b := by
  obtain ⟨_,hac,had,hbc,hbd,hcd⟩ := h.ne
  simp only [h.cut,mem_insert,mem_singleton] at he
  rcases he with he|he|he|he <;> subst e <;> simp [linkName,hac,had,hbc,hbd,hcd.symm]

omit [Fintype V] in
theorem FourLinks.inject (h : FourLinks g S a b c d) (w : S) :
    Set.InjOn (linkName a b c d) (star g w.val) := by
  intro i hi j hj he
  have same (u v : E) (hu : u ∈ border g S) (hv : v ∉ border g S)
      (hh : linkName a b c d u = linkName a b c d v) : False := by
    rw [h.off hv] at hh
    have ht := h.on_cut hu
    rw [hh] at ht
    apply hv
    rcases ht with rfl|rfl <;> simp [h.cut]
  by_cases hu : i ∈ border g S
  · by_cases hv : j ∈ border g S
    · exact h.distinct hu hv (((pin_star w.property hu).mpr hi).trans
        ((pin_star w.property hv).mpr hj).symm)
    exact (same i j hu hv he).elim
  by_cases hv : j ∈ border g S
  · exact (same j i hv hu he.symm).elim
  rwa [h.off hu,h.off hv] at he


end
end RailBridge.FactorSwap
