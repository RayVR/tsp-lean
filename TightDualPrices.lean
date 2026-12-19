import TightPooled
import MixedFarkas
import CutObjectives

/-!
# Tight-cut prices on the support

An optimum `x` of the subtour LP for a symmetric metric `c` has nonnegative prices on tight cuts.
Each tight cut with a positive price does not contain the root vertex `r`.
On each edge in the support of `x`, the sum of these cut prices is equal to `c`.
-/

namespace TightPrice

open Finset FractionalCuts CutObjectives
open scoped BigOperators Matrix

/-- An optimum `x` of the subtour LP for a symmetric metric `c` has nonnegative prices on tight
cuts that do not contain `r`.
On the support of `x`, the sum of these cut prices is equal to `c`. -/
theorem exists_prices {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {x c : V → V → ℝ}
    (hx : SubtourFeasible x) (hc : ∀ i j, c i j = c j i) (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hmin : ∀ w : V → V → ℝ, SubtourFeasible w → objective c x ≤ objective c w)
    (r : V) :
    ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ (∀ S, 0 < p S → IsTightCut x S ∧ r ∉ S) ∧
      (∀ i j, x i j ≠ 0 → c i j = ∑ S, p S * delta S i j) := by
  classical
  let g : Finset V → V × V → ℝ := fun S e =>
    if (IsTightCut x S ∧ r ∉ S) ∧ x e.1 e.2 ≠ 0 then delta S e.1 e.2 else 0
  let h : Unit → V × V → ℝ := fun _ e =>
    if x e.1 e.2 ≠ 0 then -c e.1 e.2 else 0
  have halt : ∀ d : V × V → ℝ, (∀ S, 0 ≤ g S ⬝ᵥ d) → ∃ u : Unit, h u ⬝ᵥ d ≤ 0 := by
    intro d hgd
    refine ⟨(), ?_⟩
    let d' : V → V → ℝ := fun i j => if x i j ≠ 0 then d (i, j) else 0
    let y : V → V → ℝ := fun i j => -d' i j - d' j i
    have hysymm : ∀ i j, y i j = y j i := by
      intro i j
      dsimp only [y]
      ring
    have hsupp : ∀ i j, x i j = 0 → y i j = 0 := by
      intro i j hx0
      have hji : x j i = 0 := by
        rw [hx.symm j i, hx0]
      simp [y, d', hx0, hji]
    have hobj : ∀ f : V → V → ℝ, (∀ i j, f i j = f j i) →
        objective f y = -∑ e : V × V, (if x e.1 e.2 ≠ 0 then f e.1 e.2 else 0) * d e := by
      intro f hf
      have hswap : (∑ i : V, ∑ j : V, f i j * d' j i) = ∑ i : V, ∑ j : V, f i j * d' i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hf j i]
      have hcalc : objective f y = -∑ i : V, ∑ j : V, f i j * d' i j := by
        unfold objective
        have hterm : ∀ i j : V, f i j * y i j = -(f i j * d' i j) + -(f i j * d' j i) := by
          intro i j
          dsimp only [y]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, hswap]
        ring
      rw [hcalc, Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [d']
      split_ifs <;> ring
    have hcut_rooted : ∀ S : Finset V, IsTightCut x S → r ∉ S → cutWeight y S ≤ 0 := by
      intro S hS hrS
      have h1 : cutWeight y S = -(g S ⬝ᵥ d) := by
        rw [← objective_delta hysymm S, hobj (delta S) (delta_symm S)]
        congr 1
        unfold dotProduct
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [g]
        by_cases hx0 : x e.1 e.2 = 0 <;> simp [hS, hrS, hx0]
      linarith [hgd S]
    have htight : ∀ A : Finset V, A.Nonempty → A ≠ univ →
        cutWeight x A = 2 → cutWeight y A ≤ 2 * (0 : ℝ) := by
      intro A hAne hAuniv hAeq
      have hA : IsTightCut x A := ⟨hAne, hAuniv, hAeq⟩
      have hle : cutWeight y A ≤ 0 := by
        by_cases hrA : r ∈ A
        · rw [← cutWeight_compl hysymm A]
          exact hcut_rooted Aᶜ (isTightCut_compl hx.symm hA) (by simp [hrA])
        · exact hcut_rooted A hA hrA
      linarith
    have hle0 : objective c y ≤ 0 * objective c x :=
      PooledRounding.objective_le_metric_of_tight_cuts hx hc htri hmin hysymm hsupp htight
    have hdot : h () ⬝ᵥ d = objective c y := by
      rw [hobj c hc]
      unfold dotProduct
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [h]
      split_ifs <;> ring
    linarith
  obtain ⟨a, q, ha, _, hq1, heq⟩ := MixedFarkas.mixed_alternative g h halt
  have hq_unit : q () = 1 := by
    simpa [Fintype.sum_unique] using hq1
  let p : Finset V → ℝ := fun S => if IsTightCut x S ∧ r ∉ S then a S else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · intro S
    dsimp only [p]
    split_ifs
    · exact ha S
    · exact le_rfl
  · intro S hpos
    dsimp only [p] at hpos
    by_contra hnot
    simp [hnot] at hpos
  · intro i j hxij
    have h0 := heq (i, j)
    simp only [Fintype.sum_unique, PUnit.default_eq_unit, hq_unit, one_mul] at h0
    have hh : h () (i, j) = -c i j := by
      simp [h, hxij]
    have hsum :
        (∑ S : Finset V, a S * g S (i, j)) =
          ∑ S : Finset V, p S * delta S i j := by
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [g, p]
      by_cases hS : IsTightCut x S ∧ r ∉ S
      · simp [hS, hxij]
      · simp [hS]
    rw [hh, hsum] at h0
    linarith

#print axioms exists_prices

end TightPrice
