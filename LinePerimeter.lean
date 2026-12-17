import PartitionCuts

/-!
# Residual distances in one block

The residual removes one step between different pieces. Three
different pieces must have a perimeter of four steps or more.
Each set of heights on a line has this property.
-/

namespace FractionalCuts
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- Three points on a line with a minimum separation of w. -/
theorem line_four (z : V → ℝ) (w : ℝ) (v a b : V)
    (h1 : w ≤ |z v - z a|) (h2 : w ≤ |z v - z b|) (h3 : w ≤ |z a - z b|) :
    4*w ≤ |z v - z a| + |z v - z b| + |z a - z b| := by
  rcases abs_cases (z v - z a) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (z v - z b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (z a - z b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith

def localRest (B : Finset (Finset V)) (w : ℝ) (d : V → V → ℝ) (a b : V) : ℝ :=
  d a b - (if apart B a b then w else 0)

/-- A majority in different pieces leaves a minimum of one step. -/
theorem block_perimeter (B : Finset (Finset V)) (w : ℝ) (d : V → V → ℝ)
    (hs : ∀ a b, d a b = d b a) (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hz : ∀ a b, apart B a b → w ≤ d a b)
    (hf : ∀ v a b, w ≤ d v a → w ≤ d v b → w ≤ d a b → 4*w ≤ d v a + d v b + d a b)
    (v a b : V) (hm : majority B v a b) (hr : ¬ repeatsPiece B v a b) :
    w ≤ localRest B w d v a + localRest B w d v b + localRest B w d a b := by
  have hva : ¬ ∃ A ∈ B, v ∈ A ∧ a ∈ A := fun ⟨A,hA,h⟩ => hr ⟨A,hA,Or.inl h⟩
  have hvb : ¬ ∃ A ∈ B, v ∈ A ∧ b ∈ A := fun ⟨A,hA,h⟩ => hr ⟨A,hA,.inr (.inl h)⟩
  have hab : ¬ ∃ A ∈ B, a ∈ A ∧ b ∈ A := fun ⟨A,hA,h⟩ => hr ⟨A,hA,.inr (.inr h)⟩
  unfold localRest
  by_cases hv : v ∈ covered B
  · by_cases ha : a ∈ covered B
    · have h1 : apart B v a := ⟨hv,ha,hva⟩
      rw [if_pos h1]
      by_cases hb : b ∈ covered B
      · have h2 : apart B v b := ⟨hv,hb,hvb⟩
        have h3 : apart B a b := ⟨ha,hb,hab⟩
        rw [if_pos h2,if_pos h3]
        linarith [hf v a b (hz _ _ h1) (hz _ _ h2) (hz _ _ h3)]
      rw [if_neg (show ¬apart B v b from fun h => hb h.2.1),
        if_neg (show ¬apart B a b from fun h => hb h.2.1)]
      linarith [hz _ _ h1,ht v b a,hs b a]
    have hb : b ∈ covered B := by unfold majority at hm; tauto
    have h2 : apart B v b := ⟨hv,hb,hvb⟩
    rw [if_neg (show ¬apart B v a from fun h => ha h.2.1),if_pos h2,
      if_neg (show ¬apart B a b from fun h => ha h.1)]
    linarith [hz _ _ h2,ht v a b]
  have h3 : apart B a b := by unfold majority at hm; unfold apart; tauto
  rw [if_neg (show ¬apart B v a from fun h => hv h.1),
    if_neg (show ¬apart B v b from fun h => hv h.1),if_pos h3]
  linarith [hz _ _ h3,ht a v b,hs a v]

#print axioms block_perimeter
end
end FractionalCuts
