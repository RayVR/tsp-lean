import MixedHalves

/-!
# A pentagon with disjoint squares and triangles

Only the square, triangle and pentagon sides have fractional weights.
-/

namespace SquareAxes

open Finset FractionalCuts

variable {I T V : Type} [Fintype V] [DecidableEq V]

/-- All three types of cycles have half weight on their sides. -/
structure OnePentagon (v : I × Bool × Bool → V) (t : T × Fin 3 → V)
    (p : Fin 5 → V) (x : V → V → ℝ) : Prop extends Frame v x where
  unique : Function.Injective t
  apart : ∀ a b, v a ≠ t b
  tri : ∀ i a b, a ≠ b → x (t (i,a)) (t (i,b)) = 1 / 2
  inj : Function.Injective p
  square_ne : ∀ a b, v a ≠ p b
  tri_ne : ∀ a b, t a ≠ p b
  pent : ∀ i, x (p i) (p (i+1)) = 1 / 2
  support : ∀ u w, 0 < x u w → x u w < 1 →
    (∃ i a, (u = v (i,a) ∧ w = v (i,next a)) ∨ (u = v (i,next a) ∧ w = v (i,a))) ∨
    (∃ i a b, a ≠ b ∧ u = t (i,a) ∧ w = t (i,b)) ∨
    ∃ i, (u = p i ∧ w = p (i+1)) ∨ (u = p (i+1) ∧ w = p i)

variable {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {p : Fin 5 → V} {x : V → V → ℝ}

theorem OnePentagon.covered_of_rigid [Fintype I] (h : OnePentagon v t p x)
    (hn : 3 ≤ Fintype.card V)
    (hc : ∀ {J : Type} [Fintype J] {w : J × Bool × Bool → V} {y : V → V → ℝ},
      OnePentagon w t p y → Rigid w y → ChordLift.Covered y) :
    ChordLift.Covered x := by
  let R (u z : V) : Prop :=
    (∃ i a b, a ≠ b ∧ u = t (i,a) ∧ z = t (i,b)) ∨
    ∃ i, (u = p i ∧ z = p (i+1)) ∨ (u = p (i+1) ∧ z = p i)
  refine h.toFrame.covered_of_rigid R ?_ ?_ h.support hn ?_
  · rintro _ _ (⟨i,a,b,hab,rfl,rfl⟩ | ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact h.tri i a b hab
    · exact h.pent i
    · rw [h.feasible.symm,h.pent]
  · rintro _ _ (⟨i,a,_,_,rfl,_⟩ | ⟨i,⟨rfl,_⟩ | ⟨rfl,_⟩⟩) ⟨q,hq⟩
    · exact h.apart q (i,a) hq
    · exact h.square_ne q i hq
    · exact h.square_ne q (i+1) hq
  · intro J _ w y hf hr hsub hRy hsy
    refine hc ⟨hf,h.unique,?_,?_,h.inj,?_,h.tri_ne,?_,hsy⟩ hr
    · intro a b he
      obtain ⟨q,hq⟩ := hsub ⟨a,rfl⟩
      exact h.apart q b (hq.trans he)
    · exact fun i a b hab => hRy _ _ (.inl ⟨i,a,b,hab,rfl,rfl⟩)
    · intro a b he
      obtain ⟨q,hq⟩ := hsub ⟨a,rfl⟩
      exact h.square_ne q b (hq.trans he)
    · exact fun i => hRy _ _ (.inr ⟨i,.inl ⟨rfl,rfl⟩⟩)

#print axioms OnePentagon.covered_of_rigid

end SquareAxes
