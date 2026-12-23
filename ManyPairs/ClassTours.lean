import ManyPairs.StarTours

/-!
# Price reductions on classes of zero diameter
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r v : V} {F U A : Finset V} {D : Finset E}

open FractionalCuts PairMeanCost TSPRealTours

variable [Fintype V] {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q]
    {x : V → V → ℝ}

/-- At a class of degree above two, each unit of surplus degree pays for the
removal of one specified half-edge. The list of tours is independent of the prices. -/
theorem class_star_tours (hx : SubtourFeasible x) (hh : NatScaled 2 x)
    {pi : V → Q} (hpi : Function.Surjective pi) (A : Finset Q) (m : Q → Q → ℕ)
    (hsep : ∀ v, 2 < degree (contract pi x) v → ∀ u ∈ A, contract pi x v u = 0)
    (hpay : ∀ v ∈ A, (∑ i, max (2 * contract pi x v i - m v i) 0) + 2 ≤
      degree (contract pi x) v)
    (hlast : ∀ i, ∑ u ∈ A, m u i ≤ 1) (o : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ l : Fin (3*q) → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) → (∀ i j, pi i = pi j → c i j = 0) →
      ∀ (b : ℝ) (p : Q → ℝ), 0 ≤ b → (∀ u, 0 ≤ p u) → (∀ u, p u ≤ b) →
      (∀ u ∉ A, p u = b) → (∀ i j, pi i = pi j → i ≠ j → p (pi i) = 0) →
      (∀ i j, 0 < x i j → c i j ≤ p (pi i) + p (pi j)) →
      (∑ i, pathCost c o (l i) o) ≤ (q : ℝ) * (8 * (∑ u, p u) - 4*b) := by
  obtain ⟨y,hy,hscale,hcap,hcost⟩ :=
    fixed_contraction_with_limits (by decide : 0 < 2) hpi hx hh A m hsep
      (by intro v hv; push_cast; linarith only [hpay v hv])
  have hstar (i) : ∑ j ∈ A, y i j ≤ 1/2 := by
    have hm : 2 * ∑ j ∈ A, y i j ≤ ∑ j ∈ A, (m j i : ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [hy.symm i j]
      simpa using hcap j hj i
    have h₁ : (∑ j ∈ A, (m j i : ℝ)) ≤ 1 := by exact_mod_cast hlast i
    linarith
  obtain ⟨q,hq,L,hL,hprice⟩ :=
    half_star_tours hy (by simpa [NatScaled] using hscale) A hstar (pi o)
  choose l ht heq using fun i => fiber_tour pi hpi o (hL i)
  refine ⟨q,hq,l,ht,?_⟩
  intro c cs cz ct hz b p hb hp hub hout hsingle hc
  let f := DirectedExpansion.fiberRep pi hpi
  let d (u v) := c (f u) (f v)
  have hsum := sum_comp_eq_sum_of_singleton_positive pi hpi p hsingle
  obtain ⟨a, ha, haz, hat, hle, he, ho⟩ :=
    quotient_metric hx hy pi hcost d (fun _ _ => cs _ _) (fun _ => cz _)
      (fun _ _ _ => ct _ _ _) p hp hsum
      (fun i j hij => (fiber_metric_eq c cs ct pi hpi hz i j).symm.trans_le (hc i j hij))
  have hu := hprice a ha haz hat b p hb hub hout (fun i j h => (he i j h).ge)
    (fun i j h => he i j (by rw [h]; norm_num))
  rw [ho, ← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num] at hu
  refine le_trans (sum_le_sum fun i _ => ?_) hu
  rw [heq i c cs cz ct hz]
  exact pathCost_mono d a hle _ _ _

#print axioms class_star_tours

end
end RailBridge.Paired
