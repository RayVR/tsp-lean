import OddCutPoint
import MatchingProjection

/-!
# Augmented matching law for 5-regular multigraphs

A 5-regular loopless multigraph with a 1-factor `A` gives a 6-regular
multigraph on `E ⊕ ↥A`. Each nonconstant cut has a minimum of 3 edges, and each
3-edge cut has only edges in `A`. Thus, each odd cut on `E ⊕ ↥A` has a minimum
of 6 edges. Then `odd_cut_point` and `project_labels` give a finite list of
perfect matchings on `E`. Each edge in `A` occurs in `2 / 6` of these
matchings, and each other edge occurs in `1 / 6`.
-/

namespace CyclePorts
open RailBridge Finset

theorem augmented_matching {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (d : E → V × V) (hloop : ∀ e, (d e).1 ≠ (d e).2)
    (hr : ∀ F : V → ℕ, (∑ e, (F (d e).1 + F (d e).2)) = 5 * ∑ u, F u)
    (A : Finset E) (hA : ∀ F : V → ℕ, (∑ e ∈ A, (F (d e).1 + F (d e).2)) = ∑ u, F u)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary d f)
    (hthree : ∀ f : V → Bool, boundary d f = 3 →
      ∀ e, f (d e).1 ≠ f (d e).2 → e ∈ A) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (M : J → Finset E),
      (∀ j u, ∃! e, e ∈ M j ∧ ((d e).1 = u ∨ (d e).2 = u)) ∧
      ∀ e, 6 * (univ.filter fun j => e ∈ M j).card =
        (if e ∈ A then 2 else 1) * Fintype.card J := by
  let dA : ↥A → V × V := fun e => d e.val
  let d' : E ⊕ ↥A → V × V := Sum.elim d dA
  have hA' : ∀ F : V → ℕ, (∑ e : ↥A, (F (dA e).1 + F (dA e).2)) = 1 * ∑ u, F u := by
    intro F
    rw [one_mul, ← hA F]
    exact sum_coe_sort A (fun e => F (d e).1 + F (d e).2)
  have hr' : ∀ F : V → ℕ, (∑ e, (F (d' e).1 + F (d' e).2)) = 6 * ∑ u, F u := by
    intro F
    rw [Fintype.sum_sum_type]
    have h1 := hr F
    have h2 := hA' F
    dsimp only [d', Sum.elim_inl, Sum.elim_inr]
    omega
  have he : Even (Fintype.card V) := by
    have hcard := hA (fun _ => 1)
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hcard
    exact ⟨A.card, by omega⟩
  have hloop' : ∀ e, (d' e).1 ≠ (d' e).2 := by
    rintro (e | e)
    · exact hloop e
    · exact hloop e.val
  refine project_labels (k := 6) d (by decide) hloop A hr' ?_
  refine odd_cut_point d' (by decide) hloop' hr' ?_
  intro f hf
  have hsplit : boundary d' f = boundary d f + boundary dA f := by
    simp only [boundary, Fintype.sum_sum_type, d', Sum.elim_inl, Sum.elim_inr]
  have hid := boundary_add_two_mul_internal d hr f
  have hidA := boundary_add_two_mul_internal dA hA' f
  obtain ⟨m, hm⟩ := hf
  have hnc := odd_nonconstant he f (show Odd _ from ⟨m,hm⟩)
  have hlb : 3 ≤ boundary d f := hcut f hnc
  by_cases h3 : boundary d f = 3
  · have hba : boundary dA f = boundary d f := by
      rw [boundary, boundary, sum_coe_sort A (fun e => jump (f (d e).1) (f (d e).2))]
      refine sum_subset (subset_univ A) fun e _ heA => ?_
      simp only [jump]
      split_ifs with heq
      · rfl
      · exact (heA (hthree f h3 e heq)).elim
    omega
  · omega

#print axioms augmented_matching

end CyclePorts
