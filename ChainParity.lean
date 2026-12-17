import TerminalChains
import Mathlib.GroupTheory.PGroup

/-!
Parity results for involutions in `TerminalChains`.
For one involution `τ`, the mismatch count is even.
If `f v = b` on all fixed points of `τ` and `σ`, the sum of the two mismatch counts is equal to `0` modulo `4`.
-/

namespace TerminalChains
open Finset

variable {V : Type*}

private theorem card_mod_two_of_involutive
    {τ : V → V} (hτ : Function.Involutive τ) (s : Finset V)
    (hclosed : ∀ v ∈ s, τ v ∈ s) (hnofix : ∀ v ∈ s, τ v ≠ v) :
    s.card % 2 = 0 := by
  classical
  let g : Function.End s := fun x => ⟨τ x.1, hclosed x.1 x.2⟩
  have hg : g ^ 2 ^ 1 = 1 := by
    funext x
    exact Subtype.ext (hτ x.1)
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hg
  haveI : IsEmpty (Function.fixedPoints g) :=
    ⟨fun ⟨x, hx⟩ => hnofix x.1 x.2 (congrArg Subtype.val hx)⟩
  rw [Fintype.card_coe, Fintype.card_of_isEmpty] at hmod
  exact hmod

variable [Fintype V]

private theorem card_mismatch_eq_two_mul_filter_ne
    {τ : V → V} (hτ : Function.Involutive τ) (f : V → Bool) (b : Bool) :
    (univ.filter (fun v => f v ≠ f (τ v))).card =
      2 * (univ.filter (fun v => f v ≠ b ∧ f v ≠ f (τ v))).card := by
  have hsplit :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := univ.filter (fun v => f v ≠ f (τ v))) (p := fun v => f v = b)
  have hbij :
      ((univ.filter (fun v => f v ≠ f (τ v))).filter (fun v => f v = b)).card =
        ((univ.filter (fun v => f v ≠ f (τ v))).filter (fun v => ¬ f v = b)).card := by
    refine Finset.card_bij (fun v _ => τ v) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      refine ⟨?_, ?_⟩
      · rw [hτ v]
        exact hv.1.symm
      · rw [← hv.2]
        exact hv.1.symm
    · intro v₁ _ v₂ _ h
      exact hτ.injective h
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      refine ⟨τ w, ?_, hτ w⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [hτ w]
        exact hw.1.symm
      · cases hf : f w <;> cases hft : f (τ w) <;> cases b <;> simp_all
  have hne :
      (univ.filter (fun v => f v ≠ f (τ v))).filter (fun v => ¬ f v = b) =
        univ.filter (fun v => f v ≠ b ∧ f v ≠ f (τ v)) := by
    ext v
    simp [and_comm]
  rw [hbij, hne] at hsplit
  omega

/-- The count `(univ.filter (fun v => f v ≠ f (τ v))).card` is even for each involution `τ`. -/
theorem card_mismatch_mod_two
    {τ : V → V} (hτ : Function.Involutive τ) (f : V → Bool) :
    (univ.filter (fun v => f v ≠ f (τ v))).card % 2 = 0 := by
  have h := card_mismatch_eq_two_mul_filter_ne hτ f false
  omega

private theorem card_mismatch_mod_four_eq
    {τ : V → V} (hτ : Function.Involutive τ) (f : V → Bool) (b : Bool)
    (hfix : ∀ v, τ v = v → f v = b) :
    (univ.filter (fun v => f v ≠ f (τ v))).card % 4 =
      2 * ((univ.filter (fun v => f v ≠ b)).card % 2) := by
  have hsplit :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := univ.filter (fun v => f v ≠ b)) (p := fun v => f v = f (τ v))
  have hsame_eq :
      (univ.filter (fun v => f v ≠ b)).filter (fun v => f v = f (τ v)) =
        univ.filter (fun v => f v ≠ b ∧ f v = f (τ v)) := by
    ext v
    simp
  have hdiff_eq :
      (univ.filter (fun v => f v ≠ b)).filter (fun v => ¬ f v = f (τ v)) =
        univ.filter (fun v => f v ≠ b ∧ f v ≠ f (τ v)) := by
    ext v
    simp
  rw [hsame_eq, hdiff_eq] at hsplit
  have heven : (univ.filter (fun v => f v ≠ b ∧ f v = f (τ v))).card % 2 = 0 := by
    refine card_mod_two_of_involutive hτ _ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      refine ⟨?_, ?_⟩
      · rw [← hv.2]
        exact hv.1
      · rw [hτ v]
        exact hv.2.symm
    · intro v hv htv
      simp only [mem_filter, mem_univ, true_and] at hv
      exact hv.1 (hfix v htv)
  have htwo := card_mismatch_eq_two_mul_filter_ne hτ f b
  omega

/-- If `f v = b` on all fixed points of `τ` and `σ`, the sum of the two mismatch counts is equal
to `0` modulo `4`. -/
theorem card_mismatch_add_mod_four
    {τ σ : V → V} (hτ : Function.Involutive τ) (hσ : Function.Involutive σ)
    (f : V → Bool) (b : Bool)
    (hτ_fix : ∀ v, τ v = v → f v = b) (hσ_fix : ∀ v, σ v = v → f v = b) :
    ((univ.filter (fun v => f v ≠ f (τ v))).card +
      (univ.filter (fun v => f v ≠ f (σ v))).card) % 4 = 0 := by
  have h1 := card_mismatch_mod_four_eq hτ f b hτ_fix
  have h2 := card_mismatch_mod_four_eq hσ f b hσ_fix
  omega

#print axioms card_mismatch_mod_two
#print axioms card_mismatch_add_mod_four

end TerminalChains
