import BalancedTurns.Pins

/-!
# Close a shore with two temporary edges

Use a loop for every unused name. Each surviving vertex keeps its
original star after the change of names.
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

def linkEnd (g : E → V × V) (S : Finset V) (r : S) (e : E) : S :=
  if h : pin g S e ∈ S then ⟨_,h⟩ else r

def closeLinks (g : E → V × V) (S : Finset V) (r : S) (a b c d e : E) : S × S :=
  if e = a then (linkEnd g S r a,linkEnd g S r c)
  else if e = b then (linkEnd g S r b,linkEnd g S r d)
  else interior (sideGraph g S) r e

omit [Fintype V] [DecidableEq E] in
theorem linkEnd_val (r : S) (he : e ∈ border g S) :
    (linkEnd g S r e).val = pin g S e := by
  simp [linkEnd,pin_mem he]

omit [Fintype V] in
theorem FourLinks.live (h : FourLinks g S a b c d) (r : S) {i j : E}
    (hi : i ∈ border g S) (hj : j ∈ border g S) (hn : i ≠ j) :
    linkEnd g S r i ≠ linkEnd g S r j := by
  intro k
  have hh := congrArg Subtype.val k
  rw [linkEnd_val r hi,linkEnd_val r hj] at hh
  exact hn (h.distinct hi hj hh)

omit [Fintype V] [DecidableEq E] in
private theorem interior_incident (r w : S) (e : E) :
    e ∈ star (interior (sideGraph g S) r) w ↔ e ∈ star g w.val ∧ e ∉ border g S := by
  by_cases hl : (g e).1 ∈ S <;> by_cases hr : (g e).2 ∈ S
  · simp [Paired.interior,sideGraph,sideVertex,hl,hr,Paired.star,mem_border,Subtype.ext_iff]
  · simp [Paired.interior,sideGraph,sideVertex,hl,hr,Paired.star,mem_border]
  · simp [Paired.interior,sideGraph,sideVertex,hl,hr,Paired.star,mem_border]
  have hn : (g e).1 ≠ w.val := fun h => hl (h.symm ▸ w.property)
  have hm : (g e).2 ≠ w.val := fun h => hr (h.symm ▸ w.property)
  simp [Paired.interior,sideGraph,sideVertex,hl,hr,Paired.star,mem_border,hn,hm]

omit [Fintype V] in
private theorem FourLinks.at_end (h : FourLinks g S a b c d) (r w : S) {i j : E}
    (hi : i ∈ border g S) (hj : j ∈ border g S) (hn : i ≠ j)
    (he : closeLinks g S r a b c d e = (linkEnd g S r i,linkEnd g S r j)) :
    e ∈ star (closeLinks g S r a b c d) w ↔ i ∈ star g w.val ∨ j ∈ star g w.val := by
  have hm (u) (hu : u ∈ border g S) : linkEnd g S r u = w ↔ u ∈ star g w.val := by
    rw [Subtype.ext_iff,linkEnd_val r hu,pin_star w.property hu]
  rw [← hm _ hi,← hm _ hj,Paired.star,mem_filter,he]
  have hk := h.live r hi hj hn
  by_cases hx : linkEnd g S r i = w
  · subst w
    simp [Ne.symm hk]
  simp [hx]

omit [Fintype V] in
private theorem FourLinks.image (h : FourLinks g S a b c d) (w : S) :
    e ∈ (star g w.val).image (linkName a b c d) ↔
      e = a ∧ (a ∈ star g w.val ∨ c ∈ star g w.val) ∨
      e = b ∧ (b ∈ star g w.val ∨ d ∈ star g w.val) ∨
      e ∈ star g w.val ∧ e ∉ border g S := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h.ne
  constructor
  · rintro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    by_cases hu : i ∈ border g S
    · simp only [h.cut,mem_insert,mem_singleton] at hu
      rcases hu with hu|hu|hu|hu <;> subst i <;> simp [hi,linkName,hac,had,hbc,hbd,hcd.symm]
    exact Or.inr (Or.inr (by rw [h.off hu]; exact ⟨hi,hu⟩))
  rw [mem_image]
  rintro (⟨rfl,hi|hi⟩|⟨rfl,hi|hi⟩|⟨hi,hu⟩)
  · exact ⟨e,hi,by simp [linkName,hac,had]⟩
  · exact ⟨c,hi,by simp [linkName]⟩
  · exact ⟨e,hi,by simp [linkName,hbc,hbd]⟩
  · exact ⟨d,hi,by simp [linkName,hcd.symm]⟩
  exact ⟨e,hi,h.off hu⟩

omit [Fintype V] in
theorem FourLinks.star_eq (h : FourLinks g S a b c d) (r w : S) :
    star (closeLinks g S r a b c d) w = (star g w.val).image (linkName a b c d) := by
  obtain ⟨hab,hac,_,_,hbd,_⟩ := h.ne
  ext e
  rw [h.image]
  by_cases he : e = a
  · subst e
    rw [h.at_end r w (by simp [h.cut]) (by simp [h.cut]) hac (by simp [closeLinks])]
    simp [hab,h.cut]
  by_cases hf : e = b
  · subst e
    rw [h.at_end r w (by simp [h.cut]) (by simp [h.cut]) hbd (by simp [closeLinks,he])]
    simp [he,h.cut]
  simp only [he,hf,false_and,false_or,← interior_incident r w e]
  simp [Paired.star,closeLinks,he,hf]

#print axioms FourLinks.star_eq


end
end RailBridge.FactorSwap
