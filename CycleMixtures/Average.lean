import CycleMixtures.Charges

/-!
# The average charge of the two rows

Give separate vertex weights to each row and its complement.
The expected sum of these weights pays for the mean number of components.
The two credits give a second bound on the total charge.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {X : I → Finset E}
    {u v : I → V → ℝ} {p : I → ℝ} {w : V → ℝ}

/-- A distribution of complementary pairs pays from a common vertex allowance. -/
theorem mean_charge {d e : I → Finset V → ℝ} {cap : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, Covers g (X i) (u i)) (hv : ∀ i, Covers g (univ \ X i) (v i))
    (hw : ∀ z, ∑ i, p i * (u i z + v i z) ≤ w z)
    (hd : ∀ i, Credit g (X i) (u i) (d i)) (he : ∀ i, Credit g (univ \ X i) (v i) (e i))
    (hc : ∀ B, (∑ z ∈ B, w z) ≤ ∑ z ∈ univ \ B, w z →
      min (∑ z ∈ B, w z) (∑ i, p i * (2 - d i B - e i B)) ≤ cap)
    (D : Finset E) {R : Finset V} (hr : R ∈ (clusters g D univ).parts)
    (hs : ∀ B ∈ (clusters g D univ).parts.erase R, ∑ z ∈ B, w z ≤ ∑ z ∈ univ \ B, w z) :
    ∑ i, p i * pairExcess g D (X i) ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, min cap (∑ z ∈ B, w z) := by
  let f (i : I) (B : Finset V) :=
    min (∑ z ∈ B, u i z) (1-d i B) + min (∑ z ∈ B, v i z) (1-e i B)
  have h (i : I) : pairExcess g D (X i) ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, f i B := by
    simp only [f,sum_add_distrib]
    exact add_le_add ((hu i).excess_le (hd i) D hr) ((hv i).excess_le (he i) D hr)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun B hB => ?_
  have hm : ∑ i, p i * f i B ≤ ∑ z ∈ B, w z := by
    calc
      _ ≤ ∑ i, p i * ∑ z ∈ B, (u i z + v i z) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        rw [sum_add_distrib]
        exact add_le_add (min_le_left _ _) (min_le_left _ _)
      _ ≤ _ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_le_sum fun z _ => hw z

  refine le_min ((le_min hm ?_).trans (hc B (hs B hB))) hm
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
  unfold f
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (by linarith)

#print axioms mean_charge

end
end RailBridge.CycleMixture
