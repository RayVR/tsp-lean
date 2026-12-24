import RecolorMean
import SwitchMean

/-!
# One budget for a family of changes

At every active pair, the two colors differ with probability two
thirds. For an even change, the mean decrease in state charge is
one third of the charge of the change minus the charge at zero.
This identity includes the comparison between two distant edges.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {c : (E → Bool) → ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ}

theorem PairCharges.flip_mean (P : PairCharges g u C)
    (hm : p ∈ stdSimplex ℝ I) (hx : ∀ i, Parity g (x i))
    (ht : ∀ v j, P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3)
    {Y : E → Bool} (hy : Parity g Y) :
    3 * (∑ i, p i * ((∑ v, C v (x i)) - ∑ v, C v (fun e => x i e ^^ Y e))) =
      ∑ v, (C v Y - C v (fun _ => false)) := by
  have he (i) : 3 * ((∑ v, C v (x i)) - ∑ v, C v (fun e => x i e ^^ Y e)) =
      3 * (∑ v, (C v (fun _ => false) - C v Y)) -
        18 * P.changed Y (fun e => x i e ^^ Y e) := by
    linarith only [P.two_prices hy (hx i),
      P.three_prices hy (hx i) (z := fun e => x i e ^^ Y e) (Or.inr rfl)]
  have hb := P.changed_mean ht hy
  rw [mul_sum]
  simp only [mul_left_comm (3:ℝ) (p _),he]
  simp only [mul_sub,mul_left_comm (p _) (18:ℝ),sum_sub_distrib,← sum_mul,← mul_sum,
    hm.2,one_mul]
  rw [sum_sub_distrib] at hb
  linarith only [hb]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem comparison_flip {e f : E} {γ : ℝ} (hm : p ∈ stdSimplex ℝ I)
    (ht : γ ≠ 0 → sep p x e f = 2/3) (Y : E → Bool) :
    (∑ i, p i * (γ * (2 - 3 * diff (x i e) (x i f)) -
      γ * (2 - 3 * diff (x i e ^^ Y e) (x i f ^^ Y f)))) = -γ * diff (Y e) (Y f) := by
  by_cases hz : γ = 0
  · simp [hz]
  by_cases h : Y e = Y f
  · have he (i) : diff (x i e ^^ Y e) (x i f ^^ Y f) = diff (x i e) (x i f) := by
      rw [h]
      cases Y f <;> cases x i e <;> cases x i f <;> simp [diff]
    simp [he,h,diff]
  have he (i) : diff (x i e ^^ Y e) (x i f ^^ Y f) = 1 - diff (x i e) (x i f) := by
    cases he : Y e <;> cases hf : Y f <;> cases x i e <;> cases x i f <;>
      simp [he,hf,diff] at h ⊢
  have hs := ht hz
  unfold sep rate at hs
  simp only [he,mul_sub,mul_one,mul_left_comm (p _) γ,mul_left_comm (p _) (3:ℝ),
    sum_sub_distrib,← sum_mul,← mul_sum,hm.2,hs,one_mul]
  simp only [diff,if_neg h]
  ring

/-- All changes of the state prices, including the comparison, must
fit one common budget. Only the separation of active pairs is needed. -/
theorem BalancedTest.state_budget (h4 : Quartic g) (o : {v : V // v ≠ u})
    {e f : E} {γ : ℝ}
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y e) (y f))) ρ p x H)
    (P : PairCharges g u C)
    (ht : ∀ v j, P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3)
    (he : γ ≠ 0 → sep p x e f = 2/3) :
    ∃ Q : E → ℝ, (∀ d, 0 ≤ Q d ∧ Q d ≤ (1 - ρ) * w d) ∧
      (∑ d, Q d) ≤ 1 - 2 * ρ ∧
      ∀ Y : E → Bool, Parity g Y → (∀ j, Y (r j) = false) →
        (∑ v, (C v Y - C v (fun _ => false))) - 3 * γ * diff (Y e) (Y f) +
          18 * (∑ i, p i * ((∑ d ∈ H i \ color Y true, w d) -
            ∑ b, fee (interior (rootGraph u g) o) w (color (x i) b ∪ color Y true))) ≤
          18 * ∑ d ∈ color Y true, Q d := by
  obtain ⟨Q,hQ,hs,hy⟩ := h.recolor_bound h4 o
  refine ⟨Q,hQ,hs,fun Y hY hr => ?_⟩
  have hc := hy Y hY hr
  have h₁ := P.flip_mean h.mass h.even ht hY
  have h₂ := comparison_flip h.mass he Y
  generalize (∑ i, p i * ((∑ d ∈ H i \ color Y true, w d) -
    ∑ b, fee (interior (rootGraph u g) o) w (color (x i) b ∪ color Y true))) = credit at hc ⊢
  simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib] at h₁ h₂ hc
  rw [sum_sub_distrib]
  linarith only [h₁,h₂,hc]

/-- Sum the state charges over a fractional packing of changes.
Each edge may carry at most one unit of the packing. -/
theorem BalancedTest.packed_changes (h4 : Quartic g) (o : {v : V // v ≠ u})
    {e f : E} {γ : ℝ}
    (h : BalancedTest g u r s w
      (fun y => (∑ v, C v y) + γ * (2 - 3 * diff (y e) (y f))) ρ p x H)
    (P : PairCharges g u C)
    (ht : ∀ v j, P.a v j ≠ 0 → sep p x (P.d v 0) (P.d v j.succ) = 2/3)
    (he : γ ≠ 0 → sep p x e f = 2/3)
    (Y : J → E → Bool) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hy : ∀ j, Parity g (Y j)) (hr : ∀ j k, Y j (r k) = false)
    (hw : ∀ d, (∑ j, if Y j d then a j else 0) ≤ 1) :
    (∑ j, a j * ((∑ v, (C v (Y j) - C v (fun _ => false))) -
      3 * γ * diff (Y j e) (Y j f) +
      18 * (∑ i, p i * ((∑ d ∈ H i \ color (Y j) true, w d) -
        ∑ b, fee (interior (rootGraph u g) o) w (color (x i) b ∪ color (Y j) true))))) ≤
      18 * (1 - 2 * ρ) := by
  obtain ⟨Q,hQ,hs,hY⟩ := h.state_budget h4 o P ht he
  have hh := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hY (Y j) (hy j) (hr j)) (ha j)
  simp only [mul_left_comm (a _) (18:ℝ),← mul_sum] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [repair_load]
  refine le_trans (sum_le_sum fun d _ => ?_) hs
  simpa only [color,mem_filter,mem_univ,true_and,mul_one] using
    mul_le_mul_of_nonneg_left (hw d) (hQ d).1

#print axioms PairCharges.flip_mean
#print axioms BalancedTest.state_budget
#print axioms BalancedTest.packed_changes

end
end RailBridge.Paired
