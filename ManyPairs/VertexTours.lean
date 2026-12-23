import ManyPairs.Tours
import ManyPairs.Quotient

/-!
# Vertex prices on a half-integral support

Contract the zero-cost classes and choose a short walk on the quotient.
The same tour works for all admissible metrics and prices on this partition.
-/

namespace RailBridge.Paired
open Finset FractionalCuts PairMeanCost CutObjectives TSPRealTours
open scoped Classical
noncomputable section

variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
variable {x : V → V → ℝ}

/-- The extra cost above twice the sum of the prices depends only on the quotient size. -/
theorem quotient_tour [Nontrivial Q] (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ k : ℕ, 2 * x i j = (k : ℝ))
    {pi : V → Q} (hpi : Function.Surjective pi) (r : V) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) → (∀ i j, pi i = pi j → c i j = 0) →
      ∀ (p : Q → ℝ) (b : ℝ), 0 ≤ b → (∀ i, 0 ≤ p i) → (∀ i, p i ≤ b) →
      (∀ i j, pi i = pi j → i ≠ j → p (pi i) = 0) →
      (∀ i j, 0 < x i j → c i j ≤ p (pi i) + p (pi j)) →
      3 * pathCost c r l r + 4 * b ≤ 6 * (∑ i, p (pi i)) + 2 * Fintype.card Q * b := by
  have hx2 : NatScaled 2 x := by simpa [NatScaled] using hh
  obtain ⟨y,hy,hy2,hcost⟩ := exists_fixed_contracted_of_surjective
    (by decide : 0 < 2) hpi hx hx2
  obtain ⟨l,hl,hshift⟩ := price_shift_tour hy (by simpa [NatScaled] using hy2) (pi r)
  obtain ⟨m,hm,heq⟩ := fiber_tour pi hpi r hl
  refine ⟨m,hm,?_⟩
  intro c cs cz ct hz p b hb hp hub hsingle hc
  let f := DirectedExpansion.fiberRep pi hpi
  let d (u v) := c (f u) (f v)
  have ds (i j) : d i j = d j i := cs _ _
  have dz (i) : d i i = 0 := cz _
  have dt (i j k) : d i k ≤ d i j + d j k := ct _ _ _
  have hsum := sum_comp_eq_sum_of_singleton_positive pi hpi p hsingle
  rw [heq c cs cz ct hz, hsum]
  apply hshift d ds dz dt p b hb hub
  obtain ⟨a,_,_,_,hle,he,_⟩ := quotient_metric hx hy pi hcost d ds dz dt p hp hsum
    (fun i j hij => (fiber_metric_eq c cs ct pi hpi hz i j).symm.trans_le (hc i j hij))
  exact fun i j hij => (hle i j).trans_eq (he i j hij)

#print axioms quotient_tour


theorem objective_on_support (hx : SubtourFeasible x) {c : V → V → ℝ} (p : V → ℝ)
    (hc : ∀ i j, 0 < x i j → c i j = p i + p j) :
    objective c x = 2 * ∑ i, p i := by
  rw [← objective_potential hx.symm hx.row_sum p]
  unfold objective
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases (hx.nonneg i j).eq_or_lt with he|he
  · rw [← he,mul_zero,mul_zero]
  rw [hc i j he]

#print axioms objective_on_support

/-- The sum of the deficits from the largest price can reach two full prices.
Each zero-cost class contributes only one deficit. -/
theorem vertex_price_tour [Nontrivial Q] (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ k : ℕ, 2 * x i j = (k : ℝ))
    {pi : V → Q} (hpi : Function.Surjective pi) (r : V) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) → (∀ i j, pi i = pi j → c i j = 0) →
      ∀ (p : Q → ℝ) (b : ℝ), 0 ≤ b → (∀ i, 0 ≤ p i) → (∀ i, p i ≤ b) →
      (∀ i j, pi i = pi j → i ≠ j → p (pi i) = 0) →
      (∀ i j, 0 < x i j → c i j = p (pi i) + p (pi j)) →
      (∑ i, (b - p i)) ≤ 2 * b → pathCost c r l r ≤ 4 / 3 * objective c x := by
  obtain ⟨l,hl,hbound⟩ := quotient_tour hx hh hpi r
  refine ⟨l,hl,?_⟩
  intro c cs cz ct hz p b hb hp hub hsingle hc hdef
  have ho := objective_on_support hx (fun i => p (pi i)) hc
  have h := hbound c cs cz ct hz p b hb hp hub hsingle (fun i j h => (hc i j h).le)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hdef
  rw [← sum_comp_eq_sum_of_singleton_positive pi hpi p hsingle] at hdef
  linarith only [ho,h,hdef]

#print axioms vertex_price_tour

end
end RailBridge.Paired
