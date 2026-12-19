import PairEnds
import PairOrbits
import PairRotation

/-!
# Compression of the chains between triangles

The edge involution swaps the two ends of each square.
The second involution swaps digon marks and fixes triangle marks.
Each alternating path has two terminal marks.
-/

namespace RailBridge

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pair_compress (a : Equiv.Perm (V × Bool))
    (ha : ∀ p, p.1 ≠ (a p).1)
    (h4 : ∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool => g p.1 ≠ g (a p).1).card)
    (hshape : ∀ p, a (a p) = p ∨ a (a (a p)) = p)
    (ht : ∃ p, a (a p) ≠ p) :
    ∃ (B : Type) (_ : Fintype B) (R : Equiv.Perm (B × Bool))
      (j : V × Bool → B × Bool) (i : B × Bool → V × Bool),
      (∀ p, j (twin p) = twin (j p)) ∧
      (∀ p, a (a p) = p → j (a p) = twin (j p)) ∧
      (∀ p, a (a (i p)) ≠ i p) ∧
      (∀ p, j (i p) = p) ∧
      (∀ p, a (a p) ≠ p → i (j p) = p) ∧
      (∀ p, a (i p) = i (R p)) ∧
      (∀ p, p.1 ≠ (R p).1) ∧
      (∀ g : B → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card) ∧
      (∀ p, R (R (R p)) = p) := by
  let T : Equiv.Perm (V × Bool) := ⟨twin, twin, twin_twin, twin_twin⟩
  let f := fun p => if a (a p) = p then a p else p
  have hf (p) : f (f p) = p := by
    by_cases hp : a (a p) = p <;> simp [f, hp]
  let P : Equiv.Perm (V × Bool) := ⟨f, f, hf, hf⟩
  have hfix (p) : P p = p ↔ a (a p) ≠ p := by
    have hn : a p ≠ p := fun h => ha p (congrArg Prod.fst h.symm)
    change f p = p ↔ _
    by_cases hp : a (a p) = p <;> simp [f, hp, hn]
  obtain ⟨e, u, he, he₀, hu, hu₂, hn, hT, hP⟩ :=
    first_terminal T P twin_twin twin_ne hf (pair_reach a h4 ht)
  obtain ⟨B, hB, j, i, hj, hd, hi, hji, hij⟩ :=
    label_terminals T P e u he he₀ hu hu₂ hn hT hP
  have hd' (p) (hp : a (a p) = p) : j (a p) = twin (j p) := by
    have he : P p = a p := if_pos hp
    rw [← he]
    exact hd p (by simp [hfix, hp])
  have hi' (p) := (hfix _).mp (hi p)
  have hij' (p) (hp : a (a p) ≠ p) := hij p ((hfix p).mpr hp)
  obtain ⟨R, hR⟩ := pair_rotation a ha h4 hshape j i hj hd' hi' hji hij'
  exact ⟨B, hB, R, j, i, hj, hd', hi', hji, hij', hR⟩

#print axioms pair_compress

end RailBridge
