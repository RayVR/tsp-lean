import PortTrace

/-!
# Mode and split selection for two shores

Use `TracePrices` on two four-port shores to select one response pair.
The pair uses the same regular mode on the two shores, or two compatible `FullRed` states.
The total cost is not more than the joint allowance.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F} {x : Fin 3 → ℝ} {t : ℝ} {p q : Split → ℝ}

/-- Select a regular mode or two compatible `FullRed` states with cost not more than the joint allowance. -/
theorem select_trace (hl : TracePrices g a B x t p) (hr : TracePrices h b C x t q)
    (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) (hu : (∑ i, x i) + t = 1)
    (hcompat : ∀ k, p (some k) + q (some k) ≤ 1)
    (w : E → ℝ) (v : F → ℝ) (hw : ∀ e, 0 ≤ w e) (hv : ∀ e, 0 ≤ v e) (d : ℝ) :
    ∃ S H T J, ((∃ k, Response g (ends a k) false S H ∧ Response h (ends b k) false T J ∧
        (∑ e ∈ H, w e) + (∑ e ∈ J, v e) ≤
          ((∑ e ∈ B, w e) + ∑ e ∈ C, v e) / 6 + t * d) ∨
      (∃ i j, FullRed g a i S H ∧ FullRed h b j T J ∧ (∀ k, i = some k → j ≠ some k) ∧
        (∑ e ∈ H, w e) + (∑ e ∈ J, v e) + d ≤
          ((∑ e ∈ B, w e) + ∑ e ∈ C, v e) / 6 + t * d)) := by
  obtain ⟨cl, dl, hl3, hl4, hlp⟩ := hl.price w hw
  obtain ⟨cr, dr, hr3, hr4, hrp⟩ := hr.price v hv
  have havg : (∑ k, x k * (cl k + cr k)) + t * ((∑ i, p i * dl i) + (∑ j, q j * dr j) + d) ≤
      ((∑ e ∈ B, w e) + ∑ e ∈ C, v e) / 6 + t * d := by
    simp_rw [mul_add, sum_add_distrib]
    linarith
  rcases average_cut x t hx ht hu (fun k => cl k + cr k)
      ((∑ i, p i * dl i) + (∑ j, q j * dr j) + d)
      (((∑ e ∈ B, w e) + ∑ e ∈ C, v e) / 6 + t * d) havg with
    ⟨k, hxk, hck⟩ | ⟨htpos, hd⟩
  · obtain ⟨S, H, hS, hH⟩ := hl3 k hxk
    obtain ⟨T, J, hT, hJ⟩ := hr3 k hxk
    exact ⟨S, H, T, J, Or.inl ⟨k, hS, hT, by linarith⟩⟩
  · obtain ⟨i, j, hpi, hqj, hne, hcd⟩ :=
      split_min p q dl dr hl.prob hr.prob hl.mass hr.mass hcompat
    obtain ⟨S, H, hS, hH⟩ := hl4 i htpos hpi
    obtain ⟨T, J, hT, hJ⟩ := hr4 j htpos hqj
    exact ⟨S, H, T, J, Or.inr ⟨i, j, hS, hT, hne, by linarith⟩⟩

#print axioms select_trace

end RailBridge.TwoPort
