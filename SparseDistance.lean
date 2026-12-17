import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace SparseEmbedding

private lemma pair_bound {L : Type} [DecidableEq L] {d : ℕ} {ε : ℝ}
    (he : 0 ≤ ε) (w : L → Fin d → ℝ)
    (hn : ∀ u, ∑ j, w u j * w u j = (d : ℝ))
    (hc : ∀ u v, u ≠ v → |∑ j, w u j * w v j| ≤ ε * d)
    (A B : Finset L) :
    |(∑ j, (∑ u ∈ A, w u j) * (∑ v ∈ B, w v j)) - ((A ∩ B).card : ℝ) * d| ≤
      (A.card : ℝ) * (B.card : ℝ) * (ε * d) := by
  have hprod :
      (∑ j, (∑ u ∈ A, w u j) * (∑ v ∈ B, w v j)) =
        ∑ u ∈ A, ∑ v ∈ B, ∑ j, w u j * w v j := by
    calc
      ∑ j, (∑ u ∈ A, w u j) * (∑ v ∈ B, w v j)
        = ∑ j, ∑ u ∈ A, ∑ v ∈ B, w u j * w v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul_sum]
      _ = ∑ u ∈ A, ∑ j, ∑ v ∈ B, w u j * w v j := Finset.sum_comm
      _ = ∑ u ∈ A, ∑ v ∈ B, ∑ j, w u j * w v j := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hideal :
      ((A ∩ B).card : ℝ) * d =
        ∑ u ∈ A, ∑ v ∈ B, (if u = v then (d : ℝ) else 0) := by
    calc
      ((A ∩ B).card : ℝ) * d
        = ∑ _u ∈ A ∩ B, (d : ℝ) := by simp
      _ = ∑ u ∈ A, if u ∈ B then (d : ℝ) else 0 := by
            rw [Finset.sum_ite_mem]
      _ = ∑ u ∈ A, ∑ v ∈ B, (if u = v then (d : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_ite_eq]
  have hdiff :
      (∑ j, (∑ u ∈ A, w u j) * (∑ v ∈ B, w v j)) - ((A ∩ B).card : ℝ) * d =
        ∑ u ∈ A, ∑ v ∈ B, ((∑ j, w u j * w v j) - (if u = v then (d : ℝ) else 0)) := by
    rw [hprod, hideal, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hentry :
      ∀ u ∈ A, ∀ v ∈ B,
        |(∑ j, w u j * w v j) - (if u = v then (d : ℝ) else 0)| ≤ ε * d := by
    intro u _ v _
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, hn u, sub_self, abs_zero]
      positivity
    · rw [if_neg huv, sub_zero]
      exact hc u v huv
  calc
    |(∑ j, (∑ u ∈ A, w u j) * (∑ v ∈ B, w v j)) - ((A ∩ B).card : ℝ) * d|
      = |∑ u ∈ A, ∑ v ∈ B, ((∑ j, w u j * w v j) - (if u = v then (d : ℝ) else 0))| := by
          rw [hdiff]
    _ ≤ ∑ u ∈ A, |∑ v ∈ B, ((∑ j, w u j * w v j) - (if u = v then (d : ℝ) else 0))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ A, ∑ v ∈ B, |(∑ j, w u j * w v j) - (if u = v then (d : ℝ) else 0)| :=
          Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ A, ∑ _v ∈ B, (ε * d) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hentry u hu v hv
    _ = (A.card : ℝ) * (B.card : ℝ) * (ε * d) := by
          simp [mul_assoc]

/-- This theorem gives a bound for the error of the squared distance between two sets of five elements. -/
theorem distance_bound {L : Type} [DecidableEq L] {d : ℕ} {ε : ℝ}
    (he : 0 ≤ ε) (w : L → Fin d → ℝ)
    (hn : ∀ u, ∑ j, w u j * w u j = (d:ℝ))
    (hc : ∀ u v, u ≠ v → |∑ j, w u j * w v j| ≤ ε * d)
    (S T : Finset L) (hS : S.card = 5) (hT : T.card = 5) :
    |(∑ j, ((∑ u ∈ S, w u j) - (∑ v ∈ T, w v j))^2) -
      (10 - 2 * ((S ∩ T).card:ℝ)) * d| ≤ 100 * ε * d := by
  have hSS := pair_bound he w hn hc S S
  have hST := pair_bound he w hn hc S T
  have hTS := pair_bound he w hn hc T S
  have hTT := pair_bound he w hn hc T T
  rw [Finset.inter_self, hS] at hSS
  rw [Finset.inter_self, hT] at hTT
  rw [hS, hT] at hST
  rw [Finset.inter_comm, hS, hT] at hTS
  norm_num at hSS hST hTS hTT
  have hexpand :
      (∑ j, ((∑ u ∈ S, w u j) - (∑ v ∈ T, w v j)) ^ 2) =
        (∑ j, (∑ u ∈ S, w u j) * (∑ u ∈ S, w u j))
          - (∑ j, (∑ u ∈ S, w u j) * (∑ v ∈ T, w v j))
          - (∑ j, (∑ v ∈ T, w v j) * (∑ u ∈ S, w u j))
          + (∑ j, (∑ v ∈ T, w v j) * (∑ v ∈ T, w v j)) := by
    have hpt :
        ∀ j : Fin d,
          ((∑ u ∈ S, w u j) - (∑ v ∈ T, w v j)) ^ 2 =
            (∑ u ∈ S, w u j) * (∑ u ∈ S, w u j)
              - (∑ u ∈ S, w u j) * (∑ v ∈ T, w v j)
              - (∑ v ∈ T, w v j) * (∑ u ∈ S, w u j)
              + (∑ v ∈ T, w v j) * (∑ v ∈ T, w v j) := by
      intro j
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexpand]
  rw [abs_le] at hSS hST hTS hTT ⊢
  constructor <;> linarith

#print axioms distance_bound

end SparseEmbedding
