import TurnBalance

/-!
# Pairings with minimum defect

A compact nonempty set of full pairings has a minimum value for the maximum
defect on all sides. One pairing in this set has this maximum defect and the
minimum number of sides at this value.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A compact nonempty set of pairings has a pairing with the minimum defect
bound and the minimum number of sides at that bound. -/
theorem least_defect (hc : IsCompact {T | Paired x T}) (he : ∃ T, Paired x T)
    (hn : (sides V).Nonempty) :
    ∃ T r, Paired x T ∧ (∀ S ∈ sides V, defect T S ≤ r) ∧
      (∀ U, Paired x U → ∃ S ∈ sides V, r ≤ defect U S) ∧
      ∀ U, Paired x U → (∀ S ∈ sides V, defect U S ≤ r) →
        ((sides V).filter (fun S => r ≤ defect T S)).card ≤
          ((sides V).filter (fun S => r ≤ defect U S)).card := by
  classical
  have hcoord (v a b : V) : Continuous (fun T : V → V → V → ℝ => T v a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply v))
  have hdef (S : Finset V) : Continuous (fun T : V → V → V → ℝ => defect T S) :=
    (continuous_finset_sum S fun v _ =>
      continuous_finset_sum S fun a _ =>
        continuous_finset_sum S fun b _ => hcoord v a b).sub continuous_const
  let f : (V → V → V → ℝ) → ℝ := (sides V).sup' hn fun S T => defect T S
  have hf : Continuous f := Continuous.finset_sup' hn fun S _ => hdef S
  obtain ⟨T₀, hT₀, hmin⟩ := hc.exists_isMinOn he hf.continuousOn
  let r : ℝ := f T₀
  have hle₀ : ∀ S ∈ sides V, defect T₀ S ≤ r := fun S hS =>
    (le_sup' (fun S T => defect T S) hS : (fun T => defect T S) ≤ f) T₀
  have hge : ∀ U, Paired x U → ∃ S ∈ sides V, r ≤ defect U S := by
    intro U hU
    obtain ⟨S, hS, hEq⟩ := exists_mem_eq_sup' hn (defect U)
    refine ⟨S, hS, (hmin hU).trans ?_⟩
    exact sup'_induction hn (fun A T => defect T A) (p := fun g => g U ≤ defect U S)
      (fun _ h₁ _ h₂ => max_le h₁ h₂) (fun A hA => hEq ▸ le_sup' (defect U) hA)
  have hex : ∃ k : ℕ, ∃ T, Paired x T ∧ (∀ S ∈ sides V, defect T S ≤ r) ∧
      ((sides V).filter (fun S => r ≤ defect T S)).card = k :=
    ⟨((sides V).filter (fun S => r ≤ defect T₀ S)).card, T₀, hT₀, hle₀, rfl⟩
  obtain ⟨T, hT, hle, hcard⟩ := Nat.find_spec hex
  refine ⟨T, r, hT, hle, hge, fun U hU hUle => ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨U, hU, hUle, rfl⟩

#print axioms least_defect
end
end FractionalCuts
