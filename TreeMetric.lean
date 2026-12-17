import RankOneCuts
import RootSplits

namespace HalfCuts

private theorem across_triangle {V : Type} [DecidableEq V]
    (S : Finset V) (a b d : V) :
    across S a d ≤ across S a b + across S b d := by
  unfold across
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hd : d ∈ S <;>
    simp_all

theorem lengthSum_triangle {V : Type} [DecidableEq V]
    (M : Multiset (Finset V)) (a b d : V) :
    lengthSum M a d ≤ lengthSum M a b + lengthSum M b d := by
  induction M using Multiset.induction_on with
  | empty => simp [lengthSum]
  | cons S M ih =>
      simp only [lengthSum] at ih
      simp only [lengthSum, Multiset.map_cons, Multiset.sum_cons]
      have hs := across_triangle S a b d
      omega

private theorem ceilDiv_triangle {k x y z : ℕ} (hk : 0 < k) (h : x ≤ y + z) :
    x ⌈/⌉ k ≤ y ⌈/⌉ k + z ⌈/⌉ k := by
  apply (ceilDiv_le_iff_le_mul hk).2
  have hy : y ≤ k * (y ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).1 le_rfl
  have hz : z ≤ k * (z ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).1 le_rfl
  rw [Nat.mul_add]
  omega

/-- Even cut lengths give a semimetric after the ceiling operation. -/
theorem tree_distances {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (M : Multiset (Finset V)) (he : ∀ a b, Even (lengthSum M a b)) :
    (∀ a, treePrice M k a a = 0) ∧
      (∀ a b, treePrice M k a b = treePrice M k b a) ∧
        ∀ a b d, treePrice M k a d ≤ treePrice M k a b + treePrice M k b d := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp [treePrice, halfDist, lengthSum, across]
  · intro a b
    simp [treePrice, halfDist, length_symm M a b]
  · intro a b d
    obtain ⟨xad, hxad⟩ := he a d
    obtain ⟨xab, hxab⟩ := he a b
    obtain ⟨xbd, hxbd⟩ := he b d
    have hlen := lengthSum_triangle M a b d
    have hhalf : halfDist M a d ≤ halfDist M a b + halfDist M b d := by
      simp [halfDist, hxad, hxab, hxbd]
      omega
    have hc := ceilDiv_triangle hk hhalf
    unfold treePrice
    exact_mod_cast hc

theorem price_bound {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (M : Multiset (Finset V)) (a b : V) (q : ℕ)
    (h : lengthSum M a b ≤ q * (2 * k)) :
    halfDist M a b ⌈/⌉ k ≤ q := by
  apply (ceilDiv_le_iff_le_mul hk).2
  have hhalf : halfDist M a b ≤ k * q := by
    unfold halfDist
    apply Nat.div_le_of_le_mul
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact hhalf

#print axioms tree_distances
#print axioms price_bound

end HalfCuts
