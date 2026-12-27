import LinkPaths.Spokes

/-!
# Six marks can exclude a common partition

Take the three edges of a triangle and two edges from its center
to each corner. Two groups of three marks already suffice.
A test of the incident colors at the four vertices proves failure.
-/

namespace RailBridge.FiveMarks
open Finset

open Branch SixBlock.Spokes

private def trees (e : Cell) : Fin 3 :=
  if e.2 = 1 then 0 else if e.2 = 0 then (if e.1 = 2 then 1 else 2)
  else if e.1 = 1 then 2 else 1

private theorem spans : ∀ i, Connected edge (univ.filter fun e => trees e = i) := by
  have h : ∀ i, ∀ f : Fin 4 → Bool, (∀ e, trees e = i → f (edge e).1 = f (edge e).2) →
      ∀ j, f j = f 3 := by decide +kernel
  intro i f hf u v
  have hh := h i f (fun e he => hf _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  exact (hh u).trans (hh v).symm

private def assignment (x y : Fin 3 → Fin 3) (e : Cell) : Fin 3 :=
  if e.1 = 0 then e.2 else if e.1 = 1 then x e.2 else y e.2

private theorem miss : ∀ x y : Fin 3 → Fin 3,
    (∀ a b, x a = x b → a = b) → ∃ i : Fin 3, ∃ v : Fin 4, ∀ e,
      assignment x y e = i → (edge e).1 ≠ v ∧ (edge e).2 ≠ v := by
  decide +kernel

def groups (j : Fin 2) : Finset Cell := univ.filter fun e => e.1 = j.castSucc

private theorem fails {p : Cell → Fin 3}
    (hp : ∀ i, Connected edge (univ.filter fun e => p e = i))
    (hd : ∀ j, Set.InjOn p (groups j)) : False := by
  have hi (j : Fin 2) : Function.Injective (fun b => p (j.castSucc,b)) := by
    intro a b h
    exact congrArg Prod.snd (hd j (by simp [groups]) (by simp [groups]) h)
  let u := Equiv.ofBijective _ ⟨hi 0,Finite.surjective_of_injective (hi 0)⟩
  let x b := u.symm (p (1,b))
  let y b := u.symm (p (2,b))
  have h (e) : assignment x y e = u.symm (p e) := by
    rcases e with ⟨a,b⟩
    fin_cases a
    · exact (u.symm_apply_apply b).symm
    · rfl
    rfl
  obtain ⟨i,v,hv⟩ := miss x y (fun a b he => hi 1 (u.symm.injective he))
  let f (w : Fin 4) := decide (w = v)
  have he (e) (he : e ∈ univ.filter fun e => p e = u i) : f (edge e).1 = f (edge e).2 := by
    obtain ⟨h₁,h₂⟩ := hv e (by rw [h,(mem_filter.mp he).2,u.symm_apply_apply])
    simp [f,h₁,h₂]
  obtain ⟨w,hw⟩ := exists_ne v
  have := hp (u i) f he v w
  simp [f,hw] at this

/-- The graph has three disjoint spanning trees. No connected
partition has distinct colors in each of the two marked groups. -/
theorem six_fail :
    (∃ p : Cell → Fin 3, ∀ i, Connected edge (univ.filter fun e => p e = i)) ∧
    marked.card = 6 ∧ (∀ j, (groups j).card = 3 ∧ groups j ⊆ marked) ∧
    (∀ i j, ∀ e ∈ groups i, e ∈ groups j → i = j) ∧
    ¬∃ p : Cell → Fin 3, (∀ i, Connected edge (univ.filter fun e => p e = i)) ∧
      ∀ j, Set.InjOn p (groups j) := by
  refine ⟨⟨trees,spans⟩,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i j e hi hj
    exact Fin.castSucc_injective _ ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rintro ⟨p,hp,hd⟩
  exact fails hp hd

#print axioms six_fail

end RailBridge.FiveMarks
