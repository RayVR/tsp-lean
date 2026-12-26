import RegularGraphPoint

/-!
# Positive entries and edge copies at any positive scale
-/

namespace RailBridge
open Finset FractionalCuts

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {k : ℕ}

theorem positive_copy [NeZero k] (hl : ∀ e, (g e).1 ≠ (g e).2) (e : E) :
    0 < graphPoint k g (g e).1 (g e).2 := by
  unfold graphPoint
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  apply mul_pos (by positivity)
  exact sum_pos' (fun _ _ => edgeInd_nonneg _ _ _ _)
    ⟨e,mem_univ _,by simp [edgeInd,hl e]⟩

theorem support_copy {i j : V} (hij : 0 < graphPoint k g i j) :
    ∃ e, g e = (i,j) ∨ g e = (j,i) := by
  refine Classical.byContradiction fun hn => hij.ne' ?_
  unfold graphPoint
  rw [sum_eq_zero,mul_zero]
  intro e _
  have h₁ : ¬ (i = (g e).1 ∧ j = (g e).2) :=
    fun h => hn ⟨e,Or.inl (Prod.ext h.1.symm h.2.symm)⟩
  have h₂ : ¬ (i = (g e).2 ∧ j = (g e).1) :=
    fun h => hn ⟨e,Or.inr (Prod.ext h.2.symm h.1.symm)⟩
  rw [edgeInd,if_neg h₁,if_neg h₂,add_zero]

#print axioms support_copy
#print axioms positive_copy

end RailBridge
