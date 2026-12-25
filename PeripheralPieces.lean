import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# One parity choice for all extensions of a peripheral flip

An incidence belongs to one path and one piece. Each path has two cycle indices.
For a specified pair of binary functions on the indices, the change bits on
a path must sum to zero. The displayed value must be constant on each piece.

Two tests for each type give a single choice of change bits for all pairs.
It chooses one constant index on each piece.
-/

namespace RailBridge.CycleClasses

open Finset Function

local notation "𝔽" => ZMod 2

variable {I J P X Y : Type} [Fintype I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]

/-- The incidence equations with disagreement one on the exterior cycles
suffice to find a letter for each piece. -/
theorem peripheral_pieces (path : I → J) (piece : I → P) (a : J → X) (b : J → Y) :
    (∀ (x : X → 𝔽) (y : Y → 𝔽), (∃ j : J,
      x = (fun t => if t = a j then 1 else 0) ∧
      (y = (fun t => if t = b j then 1 else 0) ∨ y = (fun t => if t = b j then 0 else 1))) →
      ∃ (u : I → 𝔽) (q : P → 𝔽),
      (∀ j, ∑ i with path i = j, u i = 0) ∧
      ∀ i, q (piece i) = x (a (path i)) +
        (1 + u i) * (1 + x (a (path i)) + y (b (path i)))) ↔
    ∃ l : P → 𝔽, (∀ j, ∑ i with path i = j, l (piece i) = 0) ∧
      ∀ i k, piece i = piece k →
        (l (piece i) = 1 → a (path i) = a (path k)) ∧
        (l (piece i) = 0 → b (path i) = b (path k)) := by
  classical
  constructor
  · intro h
    have agree (i k) (e : piece i = piece k) : a (path i) = a (path k) ∨ b (path i) = b (path k) := by
      by_contra! hn
      obtain ⟨u,q,_,hq⟩ := h (fun t => if t = a (path i) then 1 else 0)
        (fun t => if t = b (path i) then 0 else 1) ⟨path i,rfl,.inr rfl⟩
      have hi := hq i
      have hk := hq k
      have one : (1 : 𝔽) + 1 = 0 := by decide
      simp [one,e] at hi
      simp [Ne.symm hn.1,Ne.symm hn.2,one] at hk
      exact one_ne_zero (hi.symm.trans hk)
    choose! u q hu hq using fun (x : X) (y : Y) (hh : ∃ j, x = a j ∧ y = b j) =>
      h (fun t => if t = x then 1 else 0) (fun t => if t = y then 1 else 0)
        (by obtain ⟨j,rfl,rfl⟩ := hh; exact ⟨j,rfl,.inl rfl⟩)
    have exists_type (j) : ∃ k, a j = a k ∧ b j = b k := ⟨j,rfl,rfl⟩
    let bit (i : I) := u (a (path i)) (b (path i)) i
    have diag (i) : q (a (path i)) (b (path i)) (piece i) = bit i := by
      rw [hq _ _ (exists_type (path i)),if_pos rfl,if_pos rfl]
      exact (show ∀ t : 𝔽, 1+(1+t)*(1+1+1) = t by decide) _
    have change (i k) (e : piece i = piece k) :
        (a (path i) ≠ a (path k) → bit i = 0) ∧ (b (path i) ≠ b (path k) → bit i = 1) := by
      have he := (diag i).symm
      rw [e,hq _ _ (exists_type (path i))] at he
      have one : (1 : 𝔽) + 1 = 0 := by decide
      constructor
      · intro hn
        simpa [Ne.symm hn,((agree i k e).resolve_left hn).symm,one] using he
      · intro hn
        simpa [Ne.symm hn,((agree i k e).resolve_right hn).symm,one] using he
    have fac : FactorsThrough bit piece := by
      intro i k e
      by_cases ha : a (path i) = a (path k)
      · by_cases hb : b (path i) = b (path k)
        · have hsame : q (a (path i)) (b (path i)) (piece i) = q (a (path k)) (b (path k)) (piece k) := by
            rw [e,ha,hb]
          exact (diag i).symm.trans (hsame.trans (diag k))
        exact ((change i k e).2 hb).trans ((change k i e.symm).2 (Ne.symm hb)).symm
      exact ((change i k e).1 ha).trans ((change k i e.symm).1 (Ne.symm ha)).symm
    obtain ⟨l,hl⟩ := (factorsThrough_iff bit).mp fac
    have hl' (i) : l (piece i) = bit i := (congrFun hl i).symm
    refine ⟨l,fun j => ?_,fun i k e => ?_⟩
    · refine Eq.trans (sum_congr rfl ?_) (hu (a j) (b j) (exists_type j) j)
      intro i hi
      rw [hl',show bit i = u (a (path i)) (b (path i)) i from rfl,(mem_filter.mp hi).2]
    rw [hl']
    exact ⟨fun ht => Classical.byContradiction fun hn => one_ne_zero (ht.symm.trans ((change i k e).1 hn)),
      fun ht => Classical.byContradiction fun hn => zero_ne_one (ht.symm.trans ((change i k e).2 hn))⟩
  · rintro ⟨l,hpar,ht⟩ x y _
    let d (i) := x (a (path i)) + (1 + l (piece i)) * (1 + x (a (path i)) + y (b (path i)))
    have fac : FactorsThrough d piece := by
      intro i k e
      obtain h|h := (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) (l (piece i))
      · have hz : ∀ v w : 𝔽, v+(1+0)*(1+v+w) = 1+w := by decide
        simp only [d,← e,h,hz,(ht i k e).2 h]
      have ho : ∀ v w : 𝔽, v+(1+1)*(1+v+w) = v := by decide
      simp only [d,← e,h,ho,(ht i k e).1 h]
    obtain ⟨q,hq⟩ := (factorsThrough_iff d).mp fac
    exact ⟨l ∘ piece,q,hpar,fun i => (congrFun hq i).symm⟩

#print axioms peripheral_pieces

end RailBridge.CycleClasses
