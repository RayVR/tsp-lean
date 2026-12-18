import DescentDegree
import Mathlib.Combinatorics.Pigeonhole

/-!
# Three vertex colors in a linear order

At a vertex with at most eleven edges to lower vertices, one color occurs at most three times.
Give this color to the higher vertex. This preserves the bounds at lower vertices.
-/

namespace RailBridge

open Finset

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (d : V → I × I) (w : I → ℕ)

def descendingEdges (i : I) : Finset V :=
  univ.filter fun e =>
    ((d e).1 = i ∧ w (d e).2 < w i) ∨ ((d e).2 = i ∧ w (d e).1 < w i)

omit [DecidableEq V] in
theorem descent_colors (h : ∀ i, (descendingEdges d w i).card ≤ 11) :
    ∃ color : I → Fin 3,
      ∀ i, ((descendingEdges d w i).filter fun e => color (d e).1 = color (d e).2).card ≤ 3 := by
  classical
  let A := descendingEdges d w
  have hpartial (S : Finset I) : ∃ c : I → Fin 3, ∀ i ∈ S,
      ((A i).filter fun e => c (d e).1 = c (d e).2).card ≤ 3 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨i,hi,hmax⟩ := exists_max_image S w hS
        obtain ⟨c,hc⟩ := ih (S.erase i) (erase_ssubset hi)
        have hlt : (A i).card < (univ : Finset (Fin 3)).card * 4 := by
          simpa only [card_univ,Fintype.card_fin] using
            (h i).trans_lt (by decide : 11 < 3 * 4)
        obtain ⟨z,_,hz⟩ := exists_card_fiber_lt_of_card_lt_mul
          (f := fun e => c (otherEnd d i e)) hlt
        let f := Function.update c i z
        refine ⟨f,fun x hx => ?_⟩
        by_cases he : x = i
        · subst x
          apply le_trans _ (Nat.le_of_lt_succ hz)
          apply card_le_card
          intro e he
          obtain ⟨ha,hf⟩ := mem_filter.mp he
          refine mem_filter.mpr ⟨ha,?_⟩
          rcases (mem_filter.mp ha).2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · have hn : (d e).2 ≠ i := fun eq => (ne_of_lt h₂) (congrArg w eq)
            simpa [otherEnd,f,h₁,hn,eq_comm] using hf.symm
          have hn : (d e).1 ≠ i := fun eq => (ne_of_lt h₂) (congrArg w eq)
          simpa [otherEnd,f,h₁,hn] using hf
        apply le_trans _ (hc x (mem_erase.mpr ⟨he,hx⟩))
        apply card_le_card
        intro e hmem
        obtain ⟨ha,hf⟩ := mem_filter.mp hmem
        refine mem_filter.mpr ⟨ha,?_⟩
        have hne (y) (hy : w y < w x) : y ≠ i :=
          fun eq => (ne_of_lt (hy.trans_le (hmax x hx))) (congrArg w eq)
        rcases (mem_filter.mp ha).2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
          simpa [f,h₁,he,hne _ h₂] using hf
      rw [not_nonempty_iff_eq_empty.mp hS]
      exact ⟨fun _ => 0, by simp⟩
  simpa using hpartial univ

#print axioms descent_colors

end RailBridge
