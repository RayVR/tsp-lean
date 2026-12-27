import FiveMarks.Ordering
import FiveMarks.Projection
import FiveMarks.Shapes
import LinkPaths.ColorSets

/-!
# Five marks per graph

Each graph with three disjoint spanning trees can expose five
arbitrary edges. The groups can use edges from different graphs.
All three classes span and connect in one partition per graph.
-/

namespace RailBridge.FiveMarks
open Finset

open Precolor

variable {E V : Type} [Fintype E] [DecidableEq E] {M : Finset E}
    {g : E → V × V} {p : E → Fin 3} {m : Fin 5 → E}

/-- Choose one set of parts before the choice of the labels.
Each of the required equality patterns admits a connected partition. -/
theorem five_patterns (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : ∀ i, p (m i) = initial i) (hi : Function.Injective m) :
    ∃ s, ∀ t ∈ tests s, ∃ q : E → Fin 3,
      (∀ i, Connected g (univ.filter fun e => q e = i)) ∧ ∀ j, q (m j) = word t j := by
  obtain ⟨z,hz⟩ := projection hp hm
  obtain ⟨s,h⟩ := select_parts z
  refine ⟨s,?_⟩
  intro t ht
  obtain ⟨T,hT,hd⟩ := h t ht
  exact projected_extension hp hm hi hz hT hd

omit [Fintype E] in
/-- Put the parts on the actual marked edges. This applies to the
five-mark pattern and to the completed pairs on six marks. -/
theorem local_groups {n : ℕ} {v : Fin n → E} (hi : Function.Injective v)
    {s : Fin 25} {a : Fin n → Fin 3} {R : (E → Fin 3) → Prop}
    (hs : ∀ i, (univ.filter fun j => a j = i).card + (holes s i).card ≤ 3)
    (h : ∀ (z : E → Fin 3) (u : Fin 3 → Fin 3), Function.Injective u →
      (∀ i, Set.InjOn (z ∘ v) (univ.filter fun j => a j = i)) →
      (∀ i, ∀ j ∈ univ.filter (fun j => a j = i), ∀ k ∈ holes s i, z (v j) ≠ u k) →
      R z) : SlotRule R := by
  let A i := (univ.filter fun j => a j = i).image v
  refine SlotRule.parts (fun _ => ()) A (holes s) ?_ ?_ ?_ ?_
  · intro i
    exact (Nat.add_le_add_right card_image_le _).trans (hs i)
  · intro i j e hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,h'⟩ := mem_image.mp hv
    obtain rfl := hi h'
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  · intro i j _ e he hf
    by_cases b : s.val < 10
    · simp [holes,b] at he
    simp [holes,b] at he hf
    exact he.symm.trans hf
  intro z u hu hz hd
  exact h z (u ()) (hu ())
    (fun i _ ha _ hb he => hi (hz i (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) he))
    (fun i _ ha => hd _ _ (mem_image_of_mem _ ha))

/-- A graph with three disjoint spanning trees can contribute
five marks to disjoint groups across graphs. -/
theorem five (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : M.card ≤ 5) :
    SlotRule (fun z : E → Fin 3 => ∃ q : E → Fin 3,
      (∀ i, Connected g (univ.filter fun e => q e = i)) ∧ ∀ e ∈ M, q e = z e) := by
  by_cases h : M.card ≤ 4
  · exact slot_connected hp h
  obtain ⟨r,m,hr,hi,hM,he⟩ := numbered hp (show M.card = 5 by omega)
  obtain ⟨s,hs⟩ := five_patterns hr he hi
  apply local_groups (a := part s) hi (size s)
  intro z u hu hz hd
  obtain ⟨t,ht,hy⟩ := labels (s := s) (y := z ∘ m) hu hz hd
  obtain ⟨q,hq,hq'⟩ := hs t ht
  apply refine_marks hq
  intro a ha b hb hh
  rw [← hM] at ha hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  rw [hq',hq']
  exact hy _ _ hh

#print axioms five

end RailBridge.FiveMarks
