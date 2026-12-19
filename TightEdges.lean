import ShoreTransport
import GraphBoundary

/-!
# Edges in a shore and on its boundary

A boundary edge has one end in the shore. The order of the two ends is immaterial.
The four boundary edges can have a different order for each shore.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}

/-- Edges with two ends in the set. -/
def body (g : E → V × V) (S : Finset V) : Finset E :=
  univ.filter fun e => (g e).1 ∈ S ∧ (g e).2 ∈ S

/-- Edges with one end in the set. -/
def rim (g : E → V × V) (S : Finset V) : Finset E :=
  univ.filter fun e => ¬ ((g e).1 ∈ S ↔ (g e).2 ∈ S)

@[simp] theorem mem_body (e : E) : e ∈ body g S ↔ (g e).1 ∈ S ∧ (g e).2 ∈ S := by
  simp [body]

@[simp] theorem mem_rim (e : E) : e ∈ rim g S ↔ ¬ ((g e).1 ∈ S ↔ (g e).2 ∈ S) := by
  simp [rim]

theorem rim_card (g : E → V × V) (S : Finset V) :
    (rim g S).card = boundary g (fun v => decide (v ∈ S)) := by
  rw [show (rim g S).card = ∑ _e ∈ rim g S, (1 : ℕ) by simp, rim, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases ha : (g e).1 ∈ S <;> by_cases hb : (g e).2 ∈ S <;> simp [ha,hb,jump]

def core (g : E → V × V) (S : Finset V) (e : ↥(body g S)) : S × S :=
  (⟨(g e).1,((mem_body _).mp e.property).1⟩,⟨(g e).2,((mem_body _).mp e.property).2⟩)

def near (g : E → V × V) (S : Finset V) (e : ↥(rim g S)) : S :=
  if h : (g e).1 ∈ S then ⟨(g e).1,h⟩
  else ⟨(g e).2,by have hh := (mem_rim (g := g) (S := S) _).mp e.property; tauto⟩

theorem near_left (e : ↥(rim g S)) (h : (g e).1 ∈ S) :
    (near g S e).val = (g e).1 := by simp [near,h]

theorem near_right (e : ↥(rim g S)) (h : (g e).2 ∈ S) :
    (near g S e).val = (g e).2 := by
  have hn : (g e).1 ∉ S := fun ht => (mem_rim _).mp e.property (iff_of_true ht h)
  simp [near,hn]

/-- Existence of a port order and a response for all three distributions. -/
def OrderedShore (g : E → V × V) (S : Finset V) : Prop :=
  ∃ r : Fin 4 ≃ ↥(rim g S), Shore (core g S) (near g S ∘ r)

theorem OrderedShore.one (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V)
    (h : (rim g {v}).card = 4) : OrderedShore g {v} := by
  have h0 : body g {v} = ∅ := by
    ext e
    simp only [mem_body,mem_singleton,Finset.not_mem_empty,iff_false]
    exact fun he => hl e (he.1.trans he.2.symm)
  let r : Fin 4 ≃ ↥(rim g {v}) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,h])
  let d : Empty ≃ ↥(body g {v}) := Fintype.equivOfCardEq (by simp [h0])
  let a : Unit → ↥({v} : Finset V) := fun _ => ⟨v,mem_singleton_self v⟩
  have hh (u : ↥({v} : Finset V)) : a () = u := Subtype.ext (mem_singleton.mp u.property).symm
  exact ⟨r,singleton.transfer a (fun u => ⟨(),hh u⟩) d (fun _ => hh _) (fun e => e.elim)⟩

#print axioms rim_card
#print axioms OrderedShore.one

end
end CutParityLaw
