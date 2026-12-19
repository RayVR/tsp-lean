import MatchingLabels
import MixedBitLaw
import SquarePaths
import SquareThirds

/-!
# A distribution for each choice of square rows with triangles

Each edge label occurs on one sixth of the list.
The two labels of a unit edge then give one third.
-/

namespace SquareAxes

open Finset FractionalCuts
open scoped Classical

noncomputable section

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V} {x : V → V → ℝ}
    (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (a : I → Bool) [DecidableEq I]


private theorem label_triangle {J : Type} [Fintype J] (F : J → Finset (AuxEdge v t x))
    (hc : ∀ j z, ∃! e, e ∈ F j ∧ Touch h hn a e z)
    (he : ∀ e, 6 * (univ.filter fun j => e ∈ F j).card = Fintype.card J)
    (j : J) : TriState t (labelD (F j)) := by
  intro i
  let B (k : J) (p : Fin 3) := bit (labelD (F k) (t (i,p)))
  have hone (k : J) : ∃ p, B k p = 1 := by
    obtain ⟨e,⟨he',ht⟩,_⟩ := hc k (.inr i)
    rcases e with e | (e | e)
    · have hu : ∃ p, UnitSelected (F k) (t (i,p)) := by
        rcases ht with ht | ht
        · obtain ⟨p,hp⟩ := auxSlot_eq_triangle h hn a (unitArcProof e) ht
          exact ⟨p,e,he',.inl hp⟩
        obtain ⟨p,hp⟩ := auxSlot_eq_triangle h hn a (unitArcProof (reverseUnitArc h e)) ht
        exact ⟨p,e,he',.inr hp⟩
      obtain ⟨p,hp⟩ := hu
      exact ⟨p,by simp [B,bit,labelD,hp]⟩
    · simp [Touch,auxEnds] at ht
    · simp [Touch,auxEnds] at ht
  have hl (k : J) (_ : k ∈ univ) : 1 ≤ ∑ p, B k p := by
    obtain ⟨p,hp⟩ := hone k
    rw [←hp]
    exact single_le_sum (fun q _ => Nat.zero_le _) (mem_univ p)
  have hh : (∑ _ : J, 1) = ∑ k, ∑ p, B k p := by
    rw [sum_comm,Fin.sum_univ_three]
    simp only [sum_const,card_univ,smul_eq_mul,mul_one,B]
    have hf := label_freq h hn a F hc he
    have h0 := hf (t (i,0))
    have h1 := hf (t (i,1))
    have h2 := hf (t (i,2))
    omega
  exact ((sum_eq_sum_iff_of_le hl).mp hh j (mem_univ j)).symm

include h hn in
theorem Mixed.initial_law :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (D : J → V → Bool) (M : J → I → Bool), Law v x a D M := by
  obtain ⟨J,_,_,F,ht,hf⟩ := (aux_thirds_point h hn a).label_cover (auxEnds h hn a)
    (by decide) (auxEnds_loopless h hn a) (auxEnds_regular h hn a)
  exact ⟨J,inferInstance,inferInstance,fun j => labelD (F j),fun j => labelM (F j),
    fun j => h.state (label_unit h hn a F ht j) (label_count h hn a F ht j)
      (label_triangle h hn a F ht hf j),label_freq h hn a F ht hf⟩

#print axioms Mixed.initial_law

end
end SquareAxes
