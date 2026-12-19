import PrismBarrierRows
import OddBalance
import MergeLabels
import PrismBudget
import PrismTraverse

/-!
# The cost of a cycle cover with no fixed points

Each positive permutation must use only prism edges. On an odd prism, each
gap has equal horizontal multiplicities in the two rows. Each label merge costs two or more horizontal copies.
Each other merge costs two copies from the repair budget.
-/

namespace PrismBarrier

open Finset PooledRounding

variable {n : ℕ} [NeZero n]

/-- The lower bound permits arbitrary directed repair prices and permutation marginals.
The cap also applies to the diagonal. -/
theorem horizontal_lower (hn : 3 ≤ n) (hodd : Odd n)
    {I : Type} [Fintype I] {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hone : ∑ i, μ i = 1)
    (σ : I → Equiv.Perm (City n)) {b : City n × City n → ℝ} {a α : ℝ}
    (hpb : RailBridge.PartitionBounds (fun _ : I => id)
      (fun i => factorEdges (σ i)) μ b)
    (hcap : ∀ v w, factorMarginal μ σ v w + 2 * (b (v,w) + b (w,v)) ≤ α * x n a v w) :
    2 * (n : ℝ) - 2 ≤ α * n * (2 - a) :=
  necessary_of_symm_dom hμ hone σ hpb hcap (x_cross_sum hn a)
    (fun τ hτ => merge_labels τ (odd_balance hn hodd τ hτ))

/-- The rule with free marginals fails below this threshold. -/
theorem failure_below (hn : 3 ≤ n) (hodd : Odd n) {a α : ℝ}
    (ha : 0 ≤ a) (hu : a ≤ 1) (hm : 2 ≤ (n : ℝ) * a)
    (hsmall : α * n * (2 - a) < 2 * (n : ℝ) - 2) :
    FractionalCuts.SubtourFeasible (x n a) ∧
    ∀ (I : Type) [Fintype I] (μ : I → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
      ∀ σ : I → Equiv.Perm (City n),
        ¬ RailBridge.PartitionBounds (fun _ : I => id)
          (fun i => factorEdges (σ i)) μ
          (fun e : City n × City n =>
            (α * x n a e.1 e.2 - factorMarginal μ σ e.1 e.2) / 4) := by
  refine ⟨x_feasible hn ha hu hm, ?_⟩
  intro I _ μ hμ hone σ hpb
  exact not_le_of_gt hsmall (necessary hμ hone σ hpb (x_cross_sum hn a)
    (fun τ hτ => merge_labels τ (odd_balance hn hodd τ hτ)))

/-- The obstruction also applies to a table with constant positive entry `2 / 3`. -/
theorem uniform_failure (hn : 11 ≤ n) (hodd : Odd n) :
    FractionalCuts.SubtourFeasible (x n (2/3)) ∧
    (∀ v w, x n (2/3) v w = 0 ∨ x n (2/3) v w = 2/3) ∧
    ∀ (I : Type) [Fintype I] (μ : I → ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
      ∀ (σ : I → Equiv.Perm (City n)) (b : City n × City n → ℝ),
        RailBridge.PartitionBounds (fun _ : I => id) (fun i => factorEdges (σ i)) μ b →
        ∃ v w, (4/3 : ℝ) * x n (2/3) v w <
          factorMarginal μ σ v w + 2 * (b (v,w) + b (w,v)) := by
  have hn' : 3 ≤ n := by omega
  have hr : (11 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨x_feasible hn' (by norm_num) (by norm_num) (by linarith), ?_, ?_⟩
  · intro v w
    unfold x
    split_ifs <;> norm_num
  · intro I _ μ hμ hone σ b hpb
    by_contra! hcap
    have h := horizontal_lower hn' hodd hμ hone σ hpb hcap
    linarith

/-- The threshold is exact for the rule with free marginals and a cap on each entry.
The same threshold applies to all finite distributions. -/
theorem free_marginal_iff (hn : 3 ≤ n) (hodd : Odd n) {a α : ℝ}
    (hlo : 2 / (n : ℝ) ≤ a) (hhi : a ≤ 1) :
    (∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (σ : I → Equiv.Perm (City n)),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
      RailBridge.PartitionBounds (fun _ : I => id)
        (fun i => factorEdges (σ i)) μ
        (fun e : City n × City n =>
          (α * x n a e.1 e.2 - factorMarginal μ σ e.1 e.2) / 4)) ↔
      (2 * (n : ℝ) - 2) / (n * (2 - a)) ≤ α := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hd : 0 < (n : ℝ) * (2 - a) := mul_pos hn0 (by linarith)
  constructor
  · rintro ⟨I, inst, μ, σ, hμ, hone, hpb⟩
    rw [div_le_iff₀ hd, ← mul_assoc]
    exact necessary hμ hone σ hpb (x_cross_sum hn a)
      (fun τ hτ => merge_labels τ (odd_balance hn hodd τ hτ))
  · intro h
    have ha : 0 ≤ a := le_trans (by positivity) hlo
    have hrung := (sharp_ratio_conditions hn hlo hhi).2
    have hcap := hrung.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hn0.le) ha)
    rw [div_le_iff₀ hd, ← mul_assoc] at h
    obtain ⟨σ, hp, hs, _, hb⟩ := exists_traverse_partitionBounds hn h hcap
    exact ⟨Fin n, inferInstance, uniformWeight n, σ, hp, hs, hb⟩

/-- A fixed marginal equal to the table gives the repair price `x / 12`. -/
theorem no_fixed_marginal (hn : 5 ≤ n) (hodd : Odd n)
    {I : Type} [Fintype I] {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hone : ∑ i, μ i = 1)
    (σ : I → Equiv.Perm (City n)) (hm : ∀ v w, factorMarginal μ σ v w = x n 1 v w) :
    ¬ RailBridge.PartitionBounds (fun _ : I => id) (fun i => factorEdges (σ i)) μ
      (fun e : City n × City n => x n 1 e.1 e.2 / 12) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  intro hpb
  have h := horizontal_lower (by omega : 3 ≤ n) hodd hμ hone σ (α := 4/3) (a := 1) hpb
    (fun v w => by dsimp only; rw [hm, (x_feasible (by omega : 3 ≤ n)
      (a := 1) (by norm_num) le_rfl (by linarith)).symm w v]; linarith)
  linarith

#print axioms free_marginal_iff
#print axioms no_fixed_marginal
#print axioms horizontal_lower
#print axioms failure_below
#print axioms uniform_failure

end PrismBarrier
