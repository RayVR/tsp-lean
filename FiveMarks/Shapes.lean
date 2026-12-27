import FiveMarks.Profiles
import Mathlib.Data.Fintype.Basic

/-!
# Two possible forms of the local groups

Use one set of three and one set of two, or use two sets of two
and a singleton. In the second case each set has one extra position.
The labels of the three extra positions must be distinct.
-/

namespace RailBridge.FiveMarks
open Finset

def cells (s : Fin 25) (i : Fin 3) := univ.filter fun j => part s j = i

def holes (s : Fin 25) (i : Fin 3) : Finset (Fin 3) :=
  if s.val < 10 then ∅ else {i}

theorem size : ∀ s i, (cells s i).card + (holes s i).card ≤ 3 := by
  decide +kernel

private theorem check : ∀ s : Fin 25, ∀ y : Word,
    (∀ i j, part s i = part s j → y i = y j → i = j) →
    (10 ≤ s.val → ∀ i, y i ≠ part s i) →
    ∃ p ∈ tests s, ∀ i j, y i = y j → word p i = word p j := by
  decide +kernel

theorem labels {s : Fin 25} {y : Word} {u : Fin 3 → Fin 3}
    (hu : Function.Injective u) (hy : ∀ i, Set.InjOn y (cells s i))
    (hd : ∀ i, ∀ j ∈ cells s i, ∀ k ∈ holes s i, y j ≠ u k) :
    ∃ p ∈ tests s, ∀ i j, y i = y j → word p i = word p j := by
  let v := Equiv.ofBijective u ⟨hu,Finite.surjective_of_injective hu⟩
  have hi (i j) (he : part s i = part s j) (h : v.symm (y i) = v.symm (y j)) :
      i = j := hy (part s i) (by simp [cells]) (by simp [cells,he]) (v.symm.injective h)
  have hn (hs : 10 ≤ s.val) (j) : v.symm (y j) ≠ part s j :=
    fun he => hd (part s j) j (by simp [cells]) (part s j) (by simp [holes,not_lt.mpr hs])
      (v.symm_apply_eq.mp he)
  obtain ⟨p,hp,h⟩ := check s (v.symm ∘ y) hi hn
  exact ⟨p,hp,fun i j he => h i j (congrArg v.symm he)⟩

#print axioms labels

end RailBridge.FiveMarks
