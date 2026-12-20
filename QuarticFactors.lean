import RegularFactorPrice
import ParityBudget

/-!
# Two-factor partition of a four-regular multigraph

Each 4-regular, 4-edge-connected loopless multigraph splits into two disjoint
2-factors. Each factor is an even state.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {g : E → V × V}

omit [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E] in
private theorem evenState_of_deg_two {s : Finset E}
    (h2 : ∀ q : V → ℕ, (∑ e ∈ s, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v) :
    EvenState g s := by
  intro f
  have hcast := congrArg (Nat.cast : ℕ → ZMod 2) (h2 fun v => (f v).val)
  push_cast at hcast
  simp only [ZMod.natCast_zmod_val] at hcast
  rw [hcast]
  have htwo : (2 : ZMod 2) = 0 := rfl
  rw [htwo, zero_mul]

/-- Each 4-regular, 4-edge-connected loopless multigraph splits into two disjoint
2-factors. Each factor is an even state. -/
theorem quartic_factors (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 4 ≤ boundary g f) :
    ∃ T : Bool → Finset E, (∀ e, ∃! d, e ∈ T d) ∧
      (∀ d, EvenState g (T d)) ∧
      (∀ d (q : V → ℕ), (∑ e ∈ T d, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v) := by
  obtain ⟨U, hU, _⟩ := Join.factor_price (h := 2) (by decide) hg hd hc (fun _ => 0)
  let T : Bool → Finset E := fun d => if d then U else Uᶜ
  have hdeg : ∀ d (q : V → ℕ), (∑ e ∈ T d, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v := by
    intro d q
    cases d
    · have hsum := sum_add_sum_compl U (fun e => q (g e).1 + q (g e).2)
      rw [hU q, hd q] at hsum
      dsimp only [T]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simpa only [T, ↓reduceIte] using hU q
  refine ⟨T, ?_, fun d => evenState_of_deg_two (hdeg d), hdeg⟩
  intro e
  by_cases he : e ∈ U
  · refine ⟨true, by simpa only [T, ↓reduceIte] using he, ?_⟩
    intro d hd'
    cases d
    · exact absurd he (mem_compl.mp (by simpa only [T, Bool.false_eq_true, ↓reduceIte] using hd'))
    · rfl
  · refine ⟨false, by simpa only [T, Bool.false_eq_true, ↓reduceIte, mem_compl] using he, ?_⟩
    intro d hd'
    cases d
    · rfl
    · exact absurd (by simpa only [T, ↓reduceIte] using hd') he

#print axioms quartic_factors

end RailBridge
