import LinkPaths.Spokes
import LinkPaths.Renumber

/-!
# Successive replacements in a six-regular network

Every vertex can give two new triples. The expansion needs no
partition into three connected classes.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    {a : B × Hub ≃ E × Bool} {D : Finset E} {c : E → Fin 3}

variable {U F : B → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (F i)]
    {d : ∀ i, F i → U i × U i} {t : ∀ i, Hub → U i}
    {K : ∀ i, Finset (F i)} {C : ∀ i, F i → Fin 3}

/-- With degree six, the new network can serve as the quotient again.
All the port names can change. Earlier edge markings do not change. -/
theorem Orders.replace (H : Orders (baseSix a) D c)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1))
    (h : ∀ i, Response (d i) (t i) (K i) (C i))
    (hl : ∀ i e, (d i e).1 ≠ (d i e).2)
    (hr : ∀ i v, incidences (d i) (t i) (fun _ => true) (fun _ => true) true v = 6) :
    ∃ q : Sigma U × Hub ≃ (Sigma F ⊕ E) × Bool, baseSix q = varied a d t ∧
      (∀ v, Function.Injective (fun w => (q (v,w)).1)) ∧
      Orders (baseSix q) (patch D K) (Sum.elim (fun u : Sigma F => C u.1 u.2) c) := by
  obtain ⟨q,hq,hq'⟩ := number_ports (varied_loopless hd hl t) (varied_regular a hr)
  exact ⟨q,hq,hq',hq.symm ▸ H.expand hd h⟩

#print axioms Orders.replace

namespace Spokes

def triple (j : B × Fin 2) : Finset ((Σ _ : B, Cell) ⊕ E) :=
  univ.image fun s : Fin 3 => Sum.inl ⟨j.1,(j.2.castSucc,s)⟩

omit [Fintype B] [Fintype E] in
theorem three (j : B × Fin 2) : (triple (E := E) j).card = 3 := by
  unfold triple
  rw [card_image_of_injective _ (by intro s t; simp)]
  simp

omit [Fintype B] [Fintype E] in
theorem disjoint (i j : B × Fin 2) (e : (Σ _ : B, Cell) ⊕ E)
    (h : e ∈ triple i) (h' : e ∈ triple j) : i = j := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp h
  obtain ⟨t,_,ht⟩ := mem_image.mp h'
  simp at ht
  exact Prod.ext ht.1.symm ht.2.1.symm

/-- Two triples at every vertex, with no bound on the number of vertices.
The resulting orders also respect any initial marks. -/
theorem network (H : Orders (baseSix a) D c)
    (hd : ∀ i, Function.Injective (fun w => (a (i,w)).1)) :
    ∃ q : (Σ _ : B, Fin 4) × Hub ≃ ((Σ _ : B, Cell) ⊕ E) × Bool,
      baseSix q = varied a (fun _ => edge) (fun _ => port) ∧
      (∀ v, Function.Injective (fun w => (q (v,w)).1)) ∧
      ∃ z : ((Σ _ : B, Cell) ⊕ E) → Fin 3, ∃ S,
        Orders (baseSix q) S z ∧
        (∀ j : B × Fin 2, Set.InjOn z (triple (E := E) j)) ∧
        (∀ j : B × Fin 2, triple (E := E) j ⊆ S) ∧
        ∀ e ∈ D, Sum.inr e ∈ S ∧ z (.inr e) = c e := by
  obtain ⟨q,hq,hq',hc⟩ := H.replace hd (fun _ => response) (fun _ => loopless)
    (fun _ => regular)
  refine ⟨q,hq,hq',_,_,hc,?_,?_,?_⟩
  · intro j e he f hf
    obtain ⟨s,_,rfl⟩ := mem_image.mp he
    obtain ⟨t,_,rfl⟩ := mem_image.mp hf
    simp
  · intro j e he
    obtain ⟨s,_,rfl⟩ := mem_image.mp he
    simp [patch,marked]
    exact (by decide : ∀ i : Fin 2, i.castSucc ≠ 2) _
  intro e he
  simp [patch,he]

#print axioms network

end Spokes

end
end RailBridge.SixBlock
