import FiberTurns

/-!
# Cut prices and sizes for complements of fibers
-/

namespace FractionalCuts
open Finset CutObjectives

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

theorem large_complement (hn : 3 ≤ Fintype.card J) {f : V → J}
    (hf : Function.Surjective f) (j : J) :
    LargeSide (univ.filter fun v => f v = j)ᶜ := by
  let A := (univ.filter fun v => f v = j)ᶜ
  have hsub : univ.erase j ⊆ A.image f := by
    intro i hi
    obtain ⟨v,rfl⟩ := hf i
    exact mem_image.mpr ⟨v,by simp [A,(mem_erase.mp hi).1],rfl⟩
  refine ⟨le_trans ?_ ((card_le_card hsub).trans card_image_le),?_⟩
  · rw [card_erase_of_mem (mem_univ j),card_univ]
    omega
  · obtain ⟨v,hv⟩ := hf j
    intro ha
    have h : v ∈ A := by unfold A; rw [ha]; exact mem_univ v
    simp [A,hv] at h

theorem delta_complement (S : Finset V) (a b : V) : delta Sᶜ a b = delta S a b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [delta,ha,hb]

#print axioms large_complement
#print axioms delta_complement
end FractionalCuts
