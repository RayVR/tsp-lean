import SixBlocks.Independent
import TerminalSearch.Expansion

/-!
# Names for the cities and edges in a cover

Use the induced graph on each block. Each external city has four
edges to the blocks. All other links go directly between blocks.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E B : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype B] {g : E → V × V} {S : B → Finset V}

abbrev Outer (S : B → Finset V) := {v : V // ∀ i, v ∉ S i}

abbrev Direct (g : E → V × V) (S : B → Finset V) :=
  {e : E // ∃ i j, (g e).1 ∈ S i ∧ (g e).2 ∈ S j ∧ i ≠ j}

def city (S : B → Finset V) : (Σ i, ↥(S i)) ⊕ Outer S → V :=
  Sum.elim (fun w => w.2.val) Subtype.val

omit [Fintype V] [DecidableEq V] [Fintype B] in
theorem city_bijective (hu : ∀ i j v, v ∈ S i → v ∈ S j → i = j) : Function.Bijective (city S) := by
  constructor
  · rintro (⟨i,v⟩|v) (⟨j,w⟩|w) h
    · change v.val = w.val at h
      have hij := hu i j v.val v.property (h.symm ▸ w.property)
      subst j
      rw [show v = w from Subtype.ext h]
    · exact (w.property i (show w.val ∈ S i from (show v.val = w.val from h) ▸ v.property)).elim
    · exact (v.property j (show v.val ∈ S j from (show v.val = w.val from h).symm ▸ w.property)).elim
    exact congrArg Sum.inr (Subtype.ext h)
  intro v
  by_cases h : ∃ i, v ∈ S i
  · obtain ⟨i,h⟩ := h
    exact ⟨.inl ⟨i,⟨v,h⟩⟩,rfl⟩
  exact ⟨.inr ⟨v,not_exists.mp h⟩,rfl⟩

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem at_outer (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i)
    {v : Outer S} {e : E} (he : e ∈ star g v.val) :
    (∃ i, tip g v.val e ∈ S i) ∧
    (g e = (v.val,tip g v.val e) ∨ g e = (tip g v.val e,v.val)) := by
  have h := (tip_edge (g := g) (v := v.val) (a := e) (by simpa [Paired.star,border] using he)).2
  refine ⟨?_,h⟩
  obtain ⟨i,hi⟩ := hc e
  refine ⟨i,?_⟩
  rcases h with h|h <;> simpa [h,v.property] using hi

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem single_outer (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i)
    {v w : Outer S} {e : E} (hv : e ∈ star g v.val) (hw : e ∈ star g w.val) : v = w := by
  obtain ⟨⟨i,hi⟩,h⟩ := at_outer hc hv
  have hn : tip g v.val e ≠ w.val := by
    intro he
    exact w.property i (he ▸ hi)
  apply Subtype.ext
  rcases h with h|h <;> simpa [Paired.star,h,hn] using hw

def turns (S : B → Finset V) (hg : Quartic g) (v : Outer S) :
    (Bool × Bool) ≃ ↥(star g v.val) :=
  Fintype.equivOfCardEq (by simp [hg.degree])

def newLink (S : B → Finset V) (hg : Quartic g) (u : (Outer S × Bool) × Bool) : E :=
  (turns S hg u.1.1 (u.1.2,u.2)).val

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem newLink_injective (hg : Quartic g) (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i) :
    Function.Injective (newLink S hg) := by
  rintro ⟨⟨v,t⟩,b⟩ ⟨⟨w,t'⟩,b'⟩ h
  change (turns S hg v (t,b)).val = (turns S hg w (t',b')).val at h
  have hvw : v = w := single_outer hc (turns S hg v (t,b)).property
    (h.symm ▸ (turns S hg w (t',b')).property)
  subst w
  have he := (turns S hg v).injective (Subtype.ext h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rfl

#print axioms city_bijective
#print axioms newLink_injective

abbrev Internal (g : E → V × V) (S : B → Finset V) := Σ i, ↥(inside g (S i))

def edge (S : B → Finset V) (hg : Quartic g) :
    (Internal g S ⊕ Direct g S) ⊕ (Outer S × Bool) × Bool → E :=
  Sum.elim (Sum.elim (fun u => u.2.val) Subtype.val) (newLink S hg)

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem newLink_only (hg : Quartic g) {e : E}
    {i j : B} (hi : (g e).1 ∈ S i) (hj : (g e).2 ∈ S j)
    (u : (Outer S × Bool) × Bool) : e ≠ newLink S hg u := by
  intro h
  have ht : e ∈ star g u.1.1.val := h.symm ▸ (turns S hg u.1.1 (u.1.2,u.2)).property
  have hn : (g e).1 ≠ u.1.1.val := by
    intro he
    exact u.1.1.property i (he ▸ hi)
  have hn' : (g e).2 ≠ u.1.1.val := by
    intro he
    exact u.1.1.property j (he ▸ hj)
  simp [Paired.star,hn,hn'] at ht

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem edge_bijective (hg : Quartic g) (hu : ∀ i j v, v ∈ S i → v ∈ S j → i = j)
    (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i) : Function.Bijective (edge S hg) := by
  have him (u : Internal g S) := mem_inside.mp u.2.property
  have hne (u : Internal g S) (e : Direct g S) : u.2.val ≠ e.val := by
    obtain ⟨i,j,hi,hj,hij⟩ := e.property
    intro h
    rw [← h] at hi hj
    exact hij ((hu _ _ _ hi (him u).1).trans (hu _ _ _ (him u).2 hj))
  have hl (e : Internal g S ⊕ Direct g S) (u) : edge S hg (.inl e) ≠ newLink S hg u := by
    rcases e with e|e
    · exact newLink_only hg (him e).1 (him e).2 _
    obtain ⟨i,j,hi,hj,_⟩ := e.property
    exact newLink_only hg hi hj _
  constructor
  · rintro (x|u) (y|v) h
    · rcases x with ⟨i,e⟩|e <;> rcases y with ⟨j,f⟩|f
      · change e.val = f.val at h
        have hh := (him ⟨j,f⟩).1
        have hij := hu i j _ (him ⟨i,e⟩).1 (h.symm ▸ hh)
        subst j
        rw [show e = f from Subtype.ext h]
      · exact (hne ⟨i,e⟩ f h).elim
      · exact (hne ⟨j,f⟩ e h.symm).elim
      exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext h))
    · exact (hl x v h).elim
    · exact (hl y u h.symm).elim
    exact congrArg Sum.inr (newLink_injective hg hc h)
  intro e
  have ho (v : Outer S) (h : e ∈ star g v.val) : ∃ e', edge S hg e' = e := by
    obtain ⟨⟨t,b⟩,ht⟩ := (turns S hg v).surjective ⟨e,h⟩
    exact ⟨.inr ((v,t),b),congrArg Subtype.val ht⟩
  by_cases h₁ : ∃ i, (g e).1 ∈ S i
  · obtain ⟨i,hi⟩ := h₁
    by_cases h₂ : ∃ j, (g e).2 ∈ S j
    · obtain ⟨j,hj⟩ := h₂
      by_cases h : i = j
      · subst j
        exact ⟨.inl (.inl ⟨i,⟨e,mem_inside.mpr ⟨hi,hj⟩⟩⟩),rfl⟩
      exact ⟨.inl (.inr ⟨e,i,j,hi,hj,h⟩),rfl⟩
    exact ho ⟨_,not_exists.mp h₂⟩ (by
      have h : (g e).1 ≠ (g e).2 := fun ht => h₂ ⟨i,ht ▸ hi⟩
      simp [Paired.star,h])
  obtain ⟨i,h⟩ := hc e
  have h : (g e).1 ≠ (g e).2 := fun ht =>
    h₁ ⟨i,h.elim id fun he => ht.symm ▸ he⟩
  exact ho ⟨_,not_exists.mp h₁⟩ (by simp [Paired.star,h.symm])

#print axioms edge_bijective

end
end RailBridge.SixBlock.Cover
