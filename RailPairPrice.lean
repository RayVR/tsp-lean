import RailPrice

/-!
# Necessary rung budgets for two shores

The rail partition is the same on each shore.
For each state with all four contacts, at least one shore must connect its rails.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

variable {W D : Bool → Type} [∀ r, Fintype (D r)]
    (g : ∀ r, D r → W r × W r) (a : ∀ r, Bool → W r)
    {X A : Bool → Type} [∀ r, Fintype (A r)]
    (d : ∀ r, A r → X r × X r) (b : ∀ r, Bool → X r)
    {I : Type} [Fintype I] {t : I → Fin 7} {p : I → ℝ} {q : Fin 7 → ℝ}
    {E F : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (F i)]
    (e : ∀ i, E i → (Σ r, W r) × (Σ r, W r))
    (f : ∀ i, F i → (Σ r, X r) × (Σ r, X r))
    {β γ : ℝ}

/-- Each rail step has budget four thirds. Each rung has budget β. -/
def localBudget (p : I → ℝ) (β : ℝ) : Prop :=
  ∀ c : (Σ r, W r) → (Σ r, W r) → ℝ, (∀ i j, 0 ≤ c i j) →
    (∑ i, p i * ∑ x, c (e i x).1 (e i x).2) ≤
      4/3 * (∑ r, ∑ x, c ⟨r,(g r x).1⟩ ⟨r,(g r x).2⟩) +
      β * ∑ l, c (tip a (false,l)) (tip a (true,l))

variable
    (hw : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (h₀ : q 0 = q 1) (h₆ : q 6 = 1/3)

include hw ht hp h₀ h₆ in
private theorem required_budget (hl : localBudget g a e p β)
    (ha : ∀ i, 0 < p i → Attached (e i) (contacts a (t i))) (z : I → Bool)
    (hz : ∀ i, 0 < p i → z i = true → ¬ Obstructs (e i) (contacts a (t i)) (split (t i))) :
    1/3 + q 0 + (∑ i, if t i = 6 ∧ z i then p i else 0) ≤ β := by
  have hu := hl cutCost (fun _ _ => Nat.cast_nonneg _)
  have ht' : (∑ i, p i * price (t i) (z i)) ≤
      ∑ i, p i * ∑ x, cutCost (e i x).1 (e i x).2 := by
    apply sum_le_sum
    intro i _
    rcases (hw i).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (price_le (ha i h) (z i) (hz i h)) h.le
  rw [price_sum hp ht h₀ h₆ z] at ht'
  have h := ht'.trans hu
  norm_num [cutCost, tip, jump, Fintype.sum_bool] at h
  linarith only [h]

include hw ht hp h₀ h₆ in
theorem joint_lower (hl : localBudget g a e p β) (hr : localBudget d b f p γ)
    (ha : ∀ i, 0 < p i →
      Attached (e i) (contacts a (t i)) ∧ Attached (f i) (contacts b (t i)) ∧
      Connected (edges (e i) (contacts a (t i)) (f i) (contacts b (t i))) univ) :
    1/3 + q 0 ≤ β ∧ 1/3 + q 0 ≤ γ ∧ 1 + 2 * q 0 ≤ β + γ := by
  classical
  let z := fun i => decide (¬ Obstructs (e i) (contacts a (t i)) (split (t i)))
  have hz (i) : z i = true ↔ ¬ Obstructs (e i) (contacts a (t i)) (split (t i)) :=
    decide_eq_true_iff
  have hL := required_budget g a e hw ht hp h₀ h₆ hl
    (fun i hi => (ha i hi).1) z (fun i _ => (hz i).mp)
  have hR := required_budget d b f hw ht hp h₀ h₆ hr
    (fun i hi => (ha i hi).2.1) (fun i => !z i) (by
      intro i hi h
      obtain ⟨he,hf,hc⟩ := ha i hi
      apply (connected_iff (arity_pos _) he hf).mp hc
      exact by_contra fun hn => by simp [(hz i).mpr hn] at h)
  have hs : (∑ i, if t i = 6 ∧ z i then p i else 0) +
      (∑ i, if t i = 6 ∧ !z i then p i else 0) = 1/3 := by
    rw [← sum_add_distrib, ← h₆, ← hp]
    apply sum_congr rfl
    intro i _
    cases z i <;> simp
  exact ⟨le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ =>
      ite_nonneg (hw i) le_rfl)) hL,
    le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ =>
      ite_nonneg (hw i) le_rfl)) hR, by linarith only [hs,hL,hR]⟩

#print axioms joint_lower


end
end RailBridge.Join.TwoRails
