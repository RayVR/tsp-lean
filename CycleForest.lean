import PartialCycles
import SaturatedForest
import PricedForest

/-!
# Exact forest use for partial cycles

Fix a distribution on cycles with equal visit probabilities `a`.
For each subtour point `x`, the proposed forest capacities sum to `n * (1 - a)`.
This equals the mean number of edges necessary for connectivity.
Thus all the capacities hold with equality.
-/

namespace PooledRounding

open Finset FractionalCuts

variable {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    {x : V → V → ℝ} {p : I → ℝ} {σ : I → Equiv.Perm V} {a : ℝ}

/-- The forest uses each ordered pair with probability `(1 - a) * x i j / 2`. -/
theorem cycle_forest (hx : SubtourFeasible x)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hσ : ∀ s, (σ s).IsCycle) (ha : a ≤ 1)
    (hcov : ∀ i : V, (∑ s, if i ∈ (σ s).support then p s else 0) = a) :
    ∃ (J : Type) (_ : Fintype J) (z : J → ℝ) (S : J → I → Finset (V × V)),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j s, RailBridge.Connected (id : V × V → V × V) (S j s ∪ factorEdges (σ s))) ∧
      (∀ j s, ∀ A ⊆ S j s, A.Nonempty → ∃ u : V → Bool,
        (∀ e ∈ factorEdges (σ s), u e.1 = u e.2) ∧
        Odd (A.filter fun e => u e.1 ≠ u e.2).card) ∧
      ∀ e : V × V, (∑ j, z j * RailBridge.Use p (S j) e) = (1 - a) * x e.1 e.2 / 2 := by
  have hpb := cycle_completion hx hp hp1 hσ ha fun i => (hcov i).ge
  choose f hfU hfc using fun s => RailBridge.contract_count ((σ s).support)
  have hf : ∀ s, ∀ e ∈ factorEdges (σ s), f s e.1 = f s e.2 := by
    intro s e he
    have hσe : σ s e.1 = e.2 := (mem_factorEdges (σ s) e.1 e.2).mp he
    by_cases heq : e.1 = e.2
    · rw [heq]
    · have h1 : e.1 ∈ (σ s).support := Equiv.Perm.mem_support.mpr (hσe.symm ▸ Ne.symm heq)
      have h2 : e.2 ∈ (σ s).support := hσe ▸ Equiv.Perm.apply_mem_support.mpr h1
      exact hfU s e.1 h1 e.2 h2
  have hrank : ∀ s, (((univ.image (f s)).card - 1 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - ((σ s).support.card : ℝ) := by
    intro s
    have hne : (σ s).support ≠ ∅ := by
      obtain ⟨v, hv, _⟩ := hσ s
      exact nonempty_iff_ne_empty.mp ⟨v, Equiv.Perm.mem_support.mpr hv⟩
    have hnat : (univ.image (f s)).card - 1 = Fintype.card V - (σ s).support.card := by
      simpa [hne] using hfc s
    rw [hnat, Nat.cast_sub (card_le_univ (σ s).support)]
  have hmean :
      (∑ s, p s * (((univ.image (f s)).card - 1 : ℕ) : ℝ)) = (Fintype.card V : ℝ) * (1 - a) := by
    have hsupp : (∑ s, p s * ((σ s).support.card : ℝ)) = (Fintype.card V : ℝ) * a := by
      calc
        (∑ s, p s * ((σ s).support.card : ℝ))
            = ∑ s, ∑ i : V, if i ∈ (σ s).support then p s else 0 := by
          refine sum_congr rfl fun s _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ i : V, ∑ s, if i ∈ (σ s).support then p s else 0 := sum_comm
        _ = ∑ _i : V, a := sum_congr rfl fun i _ => hcov i
        _ = (Fintype.card V : ℝ) * a := by rw [sum_const, card_univ, nsmul_eq_mul]
    simp_rw [hrank, mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, hsupp]
    ring
  have hsum_b : (∑ e : V × V, (1 - a) * x e.1 e.2 / 2) = (Fintype.card V : ℝ) * (1 - a) := by
    rw [Fintype.sum_prod_type]
    have hrow (i : V) : (∑ j : V, (1 - a) * x i j / 2) = 1 - a := by
      have hfactor : (∑ j : V, (1 - a) * x i j / 2) = ((1 - a) / 2) * ∑ j : V, x i j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hfactor, hx.row_sum i]
      ring
    simp_rw [hrow, sum_const, card_univ, nsmul_eq_mul]
  exact RailBridge.saturated_forest (id : V × V → V × V) PricedForest.connected_id_univ
    (fun s => factorEdges (σ s)) p hp (fun e => (1 - a) * x e.1 e.2 / 2) hpb f hf
    (by linarith)

#print axioms cycle_forest

end PooledRounding
