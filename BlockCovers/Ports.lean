import BlockCovers.Names
import SixBlocks.Separation

/-!
# The two descriptions of each port

An edge index and the local endpoint identify a port.
Use the same pair of indices on the boundary of a block and on a link.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {V E B : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype B] {g : E → V × V} {S : B → Finset V}

abbrev Link (g : E → V × V) (S : B → Finset V) :=
  Direct g S ⊕ Outer S × Bool

def port (S : B → Finset V) (q : ∀ i, Hub ≃ ↥(border g (S i))) (u : B × Hub) : E × V :=
  let e := (q u.1 u.2).val
  (e,pin g (S u.1) e)

def foot (S : B → Finset V) (hg : Quartic g) : Link g S × Bool → E × V
  | (.inl e,b) => (e.val, side (g e.val) b)
  | (.inr (v,t),b) =>
    let e := newLink S hg ((v,t),b)
    (e,tip g v.val e)

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem port_injective (hu : ∀ i j v, v ∈ S i → v ∈ S j → i = j) (q : ∀ i, Hub ≃ ↥(border g (S i))) :
    Function.Injective (port S q) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have he := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  have hu' : (port S q (i,u)).2 ∈ S i := pin_mem (q i u).property
  have hv' : (port S q (j,v)).2 ∈ S j := pin_mem (q j v).property
  have hij := hu i j _ hu' (hv.symm ▸ hv')
  subst j
  exact Prod.ext rfl ((q i).injective (Subtype.ext he))

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem foot_injective (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i) : Function.Injective (foot S hg) := by
  rintro ⟨e|⟨v,t⟩,b⟩ ⟨e'|⟨v',t'⟩,b'⟩ h
  · have he : e = e' := Subtype.ext (congrArg Prod.fst h)
    subst e'
    have hs : side (g e.val) b = side (g e.val) b' := congrArg Prod.snd h
    cases b <;> cases b' <;> simp_all only [side,Bool.false_eq_true,↓reduceIte,hl,
      fun e => (hl e).symm]
  · obtain ⟨i,j,hi,hj,_⟩ := e.property
    exact (newLink_only hg hi hj ((v',t'),b') (congrArg Prod.fst h)).elim
  · obtain ⟨i,j,hi,hj,_⟩ := e'.property
    exact (newLink_only hg hi hj ((v,t),b) (congrArg Prod.fst h.symm)).elim
  have h' : ((v,t),b) = ((v',t'),b') :=
    newLink_injective hg hc (show newLink S hg ((v,t),b) = _ from congrArg Prod.fst h)
  exact congrArg (fun x => (Sum.inr x.1,x.2)) h'

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem foot_on_border (hg : Quartic g)
    (hu : ∀ i j v, v ∈ S i → v ∈ S j → i = j)
    (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i) (u : Link g S × Bool) :
    ∃ i, (foot S hg u).1 ∈ border g (S i) ∧ pin g (S i) (foot S hg u).1 = (foot S hg u).2 := by
  rcases u with ⟨e|⟨v,t⟩,b⟩
  · obtain ⟨i,j,hi,hj,hij⟩ := e.property
    have hi' : (g e.val).1 ∉ S j := fun h => hij (hu i j _ hi h)
    have hj' : (g e.val).2 ∉ S i := fun h => hij (hu i j _ h hj)
    cases b
    · exact ⟨i,by simp [foot,pin,side,hi,hj']⟩
    exact ⟨j,by simp [foot,pin,side,hj,hi']⟩
  let e := newLink S hg ((v,t),b)
  have he : e ∈ star g v.val := (turns S hg v (t,b)).property
  obtain ⟨⟨i,hi⟩,h⟩ := at_outer hc he
  refine ⟨i,?_⟩
  change e ∈ border g (S i) ∧ pin g (S i) e = tip g v.val e
  rcases h with h|h <;> simp [pin,h,v.property,hi]

#print axioms foot_injective
#print axioms foot_on_border

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem border_on_foot (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {i : B} {e : E} (he : e ∈ border g (S i)) :
    ∃ v, foot S hg v = (e,pin g (S i) e) := by
  have h (v : Outer S) (hv : e ∈ star g v.val) :
      ∃ u, foot S hg u = (e,tip g v.val e) := by
    obtain ⟨⟨t,b⟩,ht⟩ := (turns S hg v).surjective ⟨e,hv⟩
    have hh : newLink S hg ((v,t),b) = e := congrArg Subtype.val ht
    exact ⟨(.inr (v,t),b),by simp [foot,hh]⟩
  have hne := mem_border.mp he
  by_cases h₁ : (g e).1 ∈ S i
  · have h₂ : (g e).2 ∉ S i := by tauto
    by_cases ht : ∃ j, (g e).2 ∈ S j
    · obtain ⟨j,hj⟩ := ht
      exact ⟨(.inl ⟨e,i,j,h₁,hj,fun h => h₂ (h.symm ▸ hj)⟩,false),by simp [foot,pin,h₁,side]⟩
    simpa [tip,pin,h₁,hl] using h ⟨_,not_exists.mp ht⟩ (star_right hl e)
  have h₂ : (g e).2 ∈ S i := by tauto
  by_cases ht : ∃ j, (g e).1 ∈ S j
  · obtain ⟨j,hj⟩ := ht
    exact ⟨(.inl ⟨e,j,i,hj,h₂,fun h => h₁ (h ▸ hj)⟩,true),by simp [foot,pin,h₁,side]⟩
  simpa [tip,pin,h₁] using h ⟨_,not_exists.mp ht⟩ (star_left hl e)

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem wiring (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : ∀ i j v, v ∈ S i → v ∈ S j → i = j)
    (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i)
    (q : ∀ i, Hub ≃ ↥(border g (S i))) :
    ∃ a : B × Hub ≃ Link g S × Bool, ∀ v, port S q (a.symm v) = foot S hg v := by
  have h (v) : ∃ w, port S q w = foot S hg v := by
    obtain ⟨i,hi,hh⟩ := foot_on_border hg hu hc v
    obtain ⟨u,hu'⟩ := (q i).surjective ⟨_,hi⟩
    exact ⟨(i,u),Prod.ext (by simp [port,hu']) (by simpa only [port,hu'] using hh)⟩
  choose w hw using h
  have hb : Function.Bijective w := by
    constructor
    · intro x y he
      exact foot_injective hg hl hc ((hw x).symm.trans ((congrArg (port S q) he).trans (hw y)))
    rintro ⟨i,t⟩
    obtain ⟨v,hv⟩ := border_on_foot hg hl (q i t).property
    exact ⟨v,port_injective hu q ((hw v).trans hv)⟩
  exact ⟨(Equiv.ofBijective w hb).symm,hw⟩

#print axioms wiring

end
end RailBridge.SixBlock.Cover
