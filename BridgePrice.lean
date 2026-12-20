import SwitchCost

/-!
# Prices for a bridge and its two switches

The upper bound at a site depends on the omitted link.
The three prices give a linear bound on the selected links.
-/

namespace CircuitSwitch
open Finset

noncomputable section

def prefer (p : Bool → ℝ) (f : ℝ) : Bool := decide (p true + f ≤ p false)

/-- Price of a switch with the bridge in use. -/
def switchRate (p : Bool → ℝ) (f : ℝ) : ℝ :=
  max (p false) (p true + f) - min (p false) (p true + f)

/-- Price of the bridge at a site with a selected switch. -/
def bridgeRate (p : Bool → ℝ) (f : ℝ) : ℝ :=
  max (p false) (p true + f) - max (p false) (p true)

private lemma endpoint_mean (h t f : ℝ) :
    min h (t+f) + max h t + max h (t+f) = 3 * charge h t + f := by
  have hm := min_add_max h (t+f)
  unfold charge
  rcases le_total h t with h₁ | h₁
  · rw [min_eq_left h₁, max_eq_right h₁, abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith
  · rw [min_eq_right h₁, max_eq_left h₁, abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith

private theorem bridge_case (p : Bool → ℝ) (f : ℝ) (d : Bool)
    (X Z : Prop) [Decidable X] [Decidable Z]
    (h : X ∨ Z) (hd : ¬X → d = prefer p f) :
    p d + (if Z then (if d then f else 0) else 0) + 2/3 * (switchRate p f + bridgeRate p f) ≤
      (charge (p false) (p true) + 1/3 * f) +
      ((if X then switchRate p f else 0) + (if Z then bridgeRate p f else 0)) := by
  let H := max (p false) (p true + f)
  have hcost : p d + (if Z then (if d then f else 0) else 0) ≤
      H - (if X then 0 else switchRate p f) - (if Z then 0 else bridgeRate p f) := by
    by_cases hx : X
    · rw [if_pos hx, sub_zero]
      by_cases hz : Z
      · rw [if_pos hz, if_pos hz, sub_zero]
        cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        · exact le_max_left _ _
        · exact le_max_right _ _
      · rw [if_neg hz, if_neg hz, add_zero, bridgeRate]
        unfold H
        rw [sub_sub_cancel]
        cases d
        · exact le_max_left _ _
        · exact le_max_right _ _
    · have hz := h.resolve_left hx
      rw [if_neg hx, if_pos hz, if_pos hz, sub_zero, switchRate, hd hx]
      unfold H
      rw [sub_sub_cancel]
      by_cases he : p true + f ≤ p false
      · simp [prefer, he, min_eq_right he]
      · simp [prefer, he, min_eq_left (le_of_not_ge he)]
  have ha : (if X then 0 else switchRate p f) + (if X then switchRate p f else 0) =
      switchRate p f := by split <;> simp
  have hb : (if Z then 0 else bridgeRate p f) + (if Z then bridgeRate p f else 0) =
      bridgeRate p f := by split <;> simp
  have he : 3 * H = 3 * charge (p false) (p true) + f + switchRate p f + bridgeRate p f := by
    unfold H switchRate bridgeRate
    linarith only [endpoint_mean (p false) (p true) f]
  linarith only [ha, hb, he, hcost]

theorem bridge_cost {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
    (B : Finset R) (T : Finset I) (m : I → R) (p : I → Bool → ℝ) (f : I → ℝ)
    (d : I → Bool) (hd : ∀ i ∉ T, d i = prefer (p i) (f i))
    (h : ∀ i, i ∈ T ∨ m i ∈ B)
    (hprice : (∑ i, ((if i ∈ T then switchRate (p i) (f i) else 0) +
        (if m i ∈ B then bridgeRate (p i) (f i) else 0))) ≤
      ∑ i, 2/3 * (switchRate (p i) (f i) + bridgeRate (p i) (f i))) :
    (∑ i, p i (d i)) + (∑ i ∈ univ.filter (fun i => m i ∈ B), if d i then f i else 0) ≤
      ∑ i, (charge (p i false) (p i true) + 1/3 * f i) := by
  have hh := sum_le_sum (s := univ) fun i _ =>
    bridge_case (p i) (f i) (d i) (i ∈ T) (m i ∈ B) (h i) (hd i)
  rw [sum_filter]
  simp only [sum_add_distrib] at hh hprice ⊢
  linarith only [hh,hprice]

#print axioms bridge_cost

end
end CircuitSwitch
