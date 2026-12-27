import CycleMixtures.Charges

/-!
# The average charge of the two rows

Give separate vertex weights to each row and its complement.
The expected sum of these weights pays for the mean number of components.
The charge at a free part need never exceed two.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {X : I → Finset E}
    {u v : I → V → ℝ} {p : I → ℝ} {w : V → ℝ}

/-- A distribution of complementary pairs pays from a common vertex allowance. -/
theorem mean_charge (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hu : ∀ i, Covers g (X i) (u i)) (hv : ∀ i, Covers g (univ \ X i) (v i))
    (hw : ∀ z, ∑ i, p i * (u i z + v i z) ≤ w z)
    (D : Finset E) {R : Finset V} (hr : R ∈ (clusters g D univ).parts) :
    ∑ i, p i * pairExcess g D (X i) ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, min 2 (∑ z ∈ B, w z) := by
  let f (i : I) (B : Finset V) :=
    min 1 (∑ z ∈ B, u i z) + min 1 (∑ z ∈ B, v i z)
  have h (i : I) : pairExcess g D (X i) ≤
      ∑ B ∈ (clusters g D univ).parts.erase R, f i B := by
    simp only [f,sum_add_distrib]
    have h1 := (hu i).excess_le (zero_credit _ _ (hu i).1) D hr
    have h2 := (hv i).excess_le (zero_credit _ _ (hv i).1) D hr
    simpa only [sub_zero,min_comm] using add_le_add h1 h2
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun B _ => le_min ?_ ?_
  · calc
      _ ≤ ∑ i, p i * 2 := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (by norm_num)
      _ = _ := by rw [← sum_mul,ht,one_mul]
  · calc
      _ ≤ ∑ i, p i * ∑ z ∈ B, (u i z + v i z) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        rw [sum_add_distrib]
        exact add_le_add (min_le_right _ _) (min_le_right _ _)
      _ ≤ _ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_le_sum fun z _ => hw z

#print axioms mean_charge

end
end RailBridge.CycleMixture
