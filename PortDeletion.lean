import RotationCuts

/-!
# Connectivity after a single change at a port

Remove one port from its orbit and ignore the link to its twin.
The other ports stay connected. One link then suffices to attach the removed port.
-/

namespace RailBridge.Subdivision

open Finset

theorem connected_except_port {I : Type} [Fintype I]
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (s : I × Bool) (g : I × Bool → Bool)
    (hr : ∀ i, i ≠ s.1 → g (i,false) = g (i,true))
    (hc : ∀ p, p ≠ s → R p ≠ s → g p = g (R p))
    (hs : g s = g (R s) ∨ g s = g (twin s)) :
    ∀ p q, g p = g q := by
  classical
  let f (p : I × Bool) := if p = s then g (R s) else g p
  have hRne : R s ≠ s := fun h => hR s (congrArg Prod.fst h.symm)
  have change (p : I × Bool) (hp : f p ≠ f (R p)) : R p = s := by
    by_contra h
    by_cases he : p = s
    · exact hp (by simp [f, he, hRne])
    exact hp (by simpa [f, he, h] using hc p he h)
  have hf (p) : f p = f (R p) := by
    by_contra hp
    obtain ⟨q,hpq,hq⟩ := permutation_changes R f hp
    exact hpq (R.injective ((change p hp).trans (change q hq).symm))
  have hall (p q) : f p = f q := by
    by_contra h
    have many := triangle_cross R hR h4 f hf ⟨p,q,h⟩
    have bad (i : I) (hi : f (i, false) ≠ f (i, true)) : i = s.1 := by
      by_contra hne
      have hn (b : Bool) : (i,b) ≠ s := fun e => hne (congrArg Prod.fst e)
      exact hi (by simpa [f,hn] using hr i hne)
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp many
    exact hij ((bad i (mem_filter.mp hi).2).trans (bad j (mem_filter.mp hj).2).symm)
  have eq (p) : g p = f p := by
    by_cases hp : p = s
    · subst p
      rcases hs with hs | hs
      · simpa only [f, if_pos rfl] using hs
      have ht : twin s ≠ s := by rcases s with ⟨i,b⟩; cases b <;> simp [twin]
      exact hs.trans (by simpa [f,ht] using hall (twin s) s)
    simp [f,hp]
  exact fun p q => (eq p).trans ((hall p q).trans (eq q).symm)

#print axioms connected_except_port

end RailBridge.Subdivision
