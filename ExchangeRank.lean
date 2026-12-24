import ExchangePrice
import ComparisonMargin

/-!
# The connectivity of the two parts of a set of differences

Contract the common edges of a color and the free edges. Divide the
differences into the exchanged edges and the rest. The connectivity
function of the graphic matroid is the sum of the ranks of the parts
less the rank of their union. It bounds the increase in the sum of
the two deficits for this color.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {E W : Type} [Fintype E] [DecidableEq E]
    {G : E → W × W} {x x' Y : E → Bool}

/-- The connectivity function after contraction of C and all free edges. -/
def exchangeRank (G : E → W × W) (P C D A : Finset E) : ℝ :=
  (repairRank G C P : ℝ) + repairRank G (C ∪ D) P -
    repairRank G (C ∪ A) P - repairRank G (C ∪ (D \ A)) P

private theorem rank_union (hall : Connected G univ) (P X Z T : Finset E)
    (h : X ⊆ Z) : (repairRank G (X ∪ T) P : ℝ) + repairRank G Z P ≤
      (repairRank G X P : ℝ) + repairRank G (Z ∪ T) P := by
  simp only [repairRank_eq_fee hall]
  rw [union_right_comm X T,union_right_comm Z T]
  exact fee_union hall _ _ _ (union_subset_union h Subset.rfl)

private theorem four_ranks (hall : Connected G univ) (P C K L M N : Finset E) :
    (repairRank G (C ∪ K ∪ N) P : ℝ) + repairRank G (C ∪ L ∪ M) P ≤
      (repairRank G (C ∪ K ∪ M) P : ℝ) + repairRank G (C ∪ L ∪ N) P +
        ((repairRank G C P : ℝ) + repairRank G (C ∪ K ∪ L ∪ M ∪ N) P -
          repairRank G (C ∪ K ∪ L) P - repairRank G (C ∪ M ∪ N) P) := by
  have a := rank_union hall P (C ∪ N) (C ∪ M ∪ N) K
    (union_subset_union subset_union_left Subset.rfl)
  have b := rank_union hall P (C ∪ K ∪ M) (C ∪ K ∪ L ∪ M) N
    (union_subset_union subset_union_left Subset.rfl)
  have c := rank_union hall P C (C ∪ L) N subset_union_left
  have d := rank_union hall P (C ∪ L) (C ∪ K ∪ L) M
    (union_subset_union subset_union_left Subset.rfl)
  rw [union_right_comm C N K,show C ∪ M ∪ N ∪ K = C ∪ K ∪ M ∪ N by ac_rfl] at a
  linarith only [a,b,c,d]

/-- The two parts have nonnegative connectivity. -/
theorem exchangeRank.nonneg (hall : Connected G univ) (P C D : Finset E)
    {A : Finset E} (ha : A ⊆ D) : 0 ≤ exchangeRank G P C D A := by
  have h := rank_union hall P C (C ∪ A) (D \ A) subset_union_left
  rw [union_assoc,union_sdiff_of_subset ha] at h
  unfold exchangeRank
  linarith only [h]

/-- Bound the deficit increase without a choice of paths or repairs. -/
theorem exchangeRank.bound (hall : Connected G univ)
    (hs : ∀ d, Y d = true → x d ≠ x' d) (P : Finset E) (b : Bool) :
    (repairRank G (color (fun d => x d ^^ Y d) b) P : ℝ) +
      repairRank G (color (fun d => x' d ^^ Y d) b) P ≤
    (repairRank G (color x b) P : ℝ) + repairRank G (color x' b) P +
      exchangeRank G P (color x b ∩ color x' b) (color (fun d => x d ^^ x' d) true)
        (color Y true) := by
  let C := color x b ∩ color x' b
  let D := color (fun d => x d ^^ x' d) true
  let A := color Y true
  let K := color x b ∩ A
  let L := color x' b ∩ A
  let M := color x b ∩ (D \ A)
  let N := color x' b ∩ (D \ A)
  have h : A ⊆ D := by
    intro d hd
    simpa [D,color] using hs d (mem_filter.mp hd).2
  have hu : color x b ∪ color x' b = C ∪ D := by
    ext d
    cases b <;> cases h₁ : x d <;> cases h₂ : x' d <;> simp [C,D,color,h₁,h₂]
  have ha : C ∪ K ∪ L = C ∪ A := by
    rw [union_assoc,show K ∪ L = A by
      unfold L K
      rw [← union_inter_distrib_right,hu,inter_eq_right.mpr (h.trans subset_union_right)]]
  have hc : C ∪ M ∪ N = C ∪ (D \ A) := by
    rw [union_assoc,show M ∪ N = D \ A by
      unfold M N
      rw [← union_inter_distrib_right,hu,inter_eq_right.mpr (sdiff_subset.trans subset_union_right)]]
  have hd : C ∪ K ∪ L ∪ M ∪ N = C ∪ D := by
    rw [ha,union_assoc,show M ∪ N = D \ A by
      unfold M N
      rw [← union_inter_distrib_right,hu,inter_eq_right.mpr (sdiff_subset.trans subset_union_right)],
      union_assoc,union_sdiff_of_subset h]
  have he (d : E) :
      (d ∈ C ∪ K ∪ M ↔ d ∈ color x b) ∧ (d ∈ C ∪ L ∪ N ↔ d ∈ color x' b) ∧
      (d ∈ C ∪ L ∪ M ↔ d ∈ color (fun i => x i ^^ Y i) b) ∧
      (d ∈ C ∪ K ∪ N ↔ d ∈ color (fun i => x' i ^^ Y i) b) := by
    have hi := hs d
    simp only [C,K,L,M,N,D,A,color,mem_union,mem_filter,mem_sdiff,mem_inter,mem_univ,true_and]
    revert hi
    generalize x d = j, x' d = k, Y d = t
    cases j <;> cases k <;> cases t <;> cases b <;> decide
  have he₁ : C ∪ K ∪ M = color x b := Finset.ext fun d => (he d).1
  have he₂ : C ∪ L ∪ N = color x' b := Finset.ext fun d => (he d).2.1
  have he₃ : C ∪ L ∪ M = color (fun d => x d ^^ Y d) b := Finset.ext fun d => (he d).2.2.1
  have he₄ : C ∪ K ∪ N = color (fun d => x' d ^^ Y d) b := Finset.ext fun d => (he d).2.2.2
  have hr := four_ranks hall P C K L M N
  rw [hd,ha,hc,he₁,he₂,he₃,he₄,add_comm (repairRank _ _ _ : ℝ)] at hr
  exact hr

#print axioms exchangeRank.bound
#print axioms exchangeRank.nonneg

end
end RailBridge.Paired
