import PortLabels

/-!
# Rank loss for a color with two selected vertices

Select one vertex in each other part.
A missing color at that vertex pays for one label.
A monochromatic root can add one label if the first selected part has at most two ports.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J]
    {g : E → Option V × Option V} {e : Fin 4 → E} {b : Fin 4 → V} {r : V}
    {x : E → Bool} {l : V → J} {f : V → V}

theorem active_deficit (hg : Quartic g) (he : Ports g e)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hx : Parity g x) (c : Bool) (hl : Function.Surjective l)
    (hf : Respects (interior g r) l (color x c) f)
    (hc : ∀ z : Option V → Bool, Flat g (color x c) z → ∀ u v : V,
      (∃ d ∈ star g (some u), x d = c) → (∃ d ∈ star g (some v), x d = c) →
      z (some u) = z (some v))
    {s a : V} (hs : ∃ d ∈ star g (some s), x d = c)
    (ha : ∃ d ∈ star g (some a), x d = c) :
    deficit f ≤
      (((univ.erase (l s)).erase (l a)).filter fun j =>
        ∀ d ∈ star g (some (Function.surjInv hl j)), x d ≠ c).card +
        if (univ.filter fun j => l (b j) = l s).card ≤ 2 ∧ (∀ j, x (e j) = c)
        then 1 else 0 := by
  let A := univ.filter fun v => ∃ d ∈ star g (some v), x d = c
  let M := ((univ.erase (l s)).erase (l a)).filter fun j =>
    ∀ d ∈ star g (some (Function.surjInv hl j)), x d ≠ c
  have hsub : univ.image f ⊆ A.image f ∪ M.image (f ∘ Function.surjInv hl) := by
    intro t ht
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    by_cases hm : f v ∈ A.image f
    · exact mem_union_left _ hm
    have hn (u) (h : l u = l v) : ¬ ∃ d ∈ star g (some u), x d = c :=
      fun hu => hm (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,hf.2 u v h⟩)
    have hvs : l v ≠ l s := fun h => hn s h.symm hs
    have hva : l v ≠ l a := fun h => hn a h.symm ha
    have hi := Function.surjInv_eq hl (l v)
    exact mem_union_right _ (mem_image.mpr ⟨l v,mem_filter.mpr
      ⟨by simp [hva,hvs],fun d hd hh => hn _ hi ⟨d,hd,hh⟩⟩,hf.2 _ _ hi⟩)
  have hall : (univ.image f).card ≤ (A.image f).card + M.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  change (univ.image f).card - 1 ≤ M.card + _
  by_cases h : 1 < (A.image f).card
  · obtain ⟨hd,hu,hn⟩ := two_port_labels he hb (even_color hx hg c) hf
      (A := A) (fun z hz u h₁ v h₂ => hc z hz u v (mem_filter.mp h₁).2 (mem_filter.mp h₂).2) h
    rw [if_pos (And.intro (hn s) (fun j => (mem_filter.mp (hu j)).2))]
    omega
  omega

#print axioms active_deficit
end
end RailBridge.Paired
