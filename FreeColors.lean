import RepairLaw
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two colors with a set of free edges

Each color must connect each of two graphs on the same vertex set.
A fifth graph uses the same edge indices, but can have a different vertex set.
Keep a connected set in this graph for the parity correction.
-/

namespace RailBridge.Binary

open Finset

noncomputable section

variable {V W E : Type} [Fintype E] [DecidableEq E]

/-- The joint rank bound gives a free choice of colors on the fifth set. -/
theorem free_colors {g : E → V × V} {h : E → W × W}
    (hg : Connected g univ) (hh : Connected h univ)
    (S : ZMod 2 → Finset E)
    (hr : ∀ P, 2 * (repairRank g (S 0) P + repairRank g (S 1) P) +
      repairRank h ∅ P ≤ P.card) :
    ∃ D : Finset E, Connected h D ∧ ∃ y₀ : E → ZMod 2,
      ∀ y : E → ZMod 2, (∀ e ∉ D, y e = y₀ e) →
      ∀ a b : ZMod 2, Connected g (S a ∪ (univ.filter fun e => y e = b)) := by
  classical
  let I := Option (ZMod 2 × ZMod 2)
  let A : I → Type := fun i => i.elim W fun _ => V
  let G : (i : I) → E → A i × A i
    | none => h
    | some _ => g
  let T : I → Finset E := fun i => i.elim ∅ fun j => S j.1
  have hall : ∀ i, Connected (G i) univ := by
    rintro (_ | _)
    · exact hh
    · exact hg
  have hpack : ∀ P, (∑ i, repairRank (G i) (T i) P) ≤ ∑ _e ∈ P, 1 := by
    intro P
    dsimp only [I]
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    change repairRank h ∅ P + (∑ a : Fin 2, ∑ _b : Fin 2, repairRank g (S a) P) ≤ _
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, sum_const, smul_eq_mul, mul_one]
    change repairRank h ∅ P + (repairRank g (S 0) P + repairRank g (S 0) P +
      (repairRank g (S 1) P + repairRank g (S 1) P)) ≤ P.card
    have := hr P
    omega
  obtain ⟨F, hF, hc⟩ := repair_pack (V := A) (g := G) (S := T)
    (b := fun _ => 1) hall hpack
  have unique (e : E) (i j : I) (hi : e ∈ F i) (hj : e ∈ F j) : i = j := by
    have hu : (univ.filter fun k => e ∈ F k).card ≤ 1 := by
      rw [card_filter]
      exact hc e
    exact card_le_one.mp hu i (by simp [hi]) j (by simp [hj])
  let y₀ : E → ZMod 2 := fun e => if ∃ a, e ∈ F (some (a, 1)) then 1 else 0
  refine ⟨F none, ?_, y₀, ?_⟩
  · have ht : Connected h (∅ ∪ F none) := hF none
    simpa using ht
  intro y hy a b
  apply connected_mono (show Connected g (S a ∪ F (some (a,b))) from hF (some (a,b)))
  apply union_subset_union Subset.rfl
  intro e he
  have he' : e ∉ F none := fun hm => by cases unique e _ _ he hm
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [hy e he']
  dsimp only [y₀]
  split
  · next h =>
      obtain ⟨c, hc⟩ := h
      exact congrArg Prod.snd (Option.some.inj (unique e _ _ hc he))
  · next h =>
      rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) b with hb | hb
      · exact hb.symm
      · exact (h ⟨a, by rwa [← hb]⟩).elim

#print axioms free_colors

end
end RailBridge.Binary
