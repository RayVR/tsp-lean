import RootedError
import ZeroPriceNeighbor

/-!
# A distance bound from a zero residual edge

Each label has a neighbor of residual price zero.
A path from that neighbor controls the adjusted length at the original label.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The total error and the split slack pay for a positive adjustment at one end of any path. -/
theorem adjusted_distance (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q p : V → ℕ)
    (hm : ∀ S ∈ L, large S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (u : ℕ) (hcap : ∀ a b, lengthSum L a b ≤ k+u) (f : V → V → ℕ)
    (hs : ∀ i j, f i j = f j i)
    (hf : objective (fun i j => (f i j : ℝ)) (used U) < 2) :
    let s := fun i => (q i:ℝ) - k * (p i:ℝ)
    let Z := weigh U (triError k q (lengthSum L)) + totalSpare U L
    (∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2 * k * (f i j : ℝ)) →
    (∀ i, Z < k + s i) →
    ∀ i j, (lengthSum L i j:ℝ) + s i ≤ (k:ℝ) + u + Z := by
  intro s Z hc hneg i j
  have hn : 0 ≤ Z := add_nonneg (error_nonneg hu _ _ _) (totalSpare_nonneg hu L hm)
  rcases le_or_gt (s i) 0 with hi | hi
  · have h : (lengthSum L i j:ℝ) ≤ (k:ℝ) + u := by exact_mod_cast hcap i j
    linarith only [hn,hi,h]
  obtain ⟨v,_,_,hv⟩ := zero_price_neighbor hu.feasible f hs hf i
  have hdist : (lengthSum L i v:ℝ) + s i + s v ≤ 0 := by
    have ht := hc i v
    rw [hv,Nat.cast_zero,mul_zero] at ht
    linarith only [ht,Nat.cast_nonneg (α := ℝ) (armError k q (lengthSum L) i v)]
  have hpn : 1 ≤ p v := by
    by_contra! hp
    have hv0 : s v = (q v:ℝ) := by simp only [s,show p v = 0 by omega,Nat.cast_zero,mul_zero,sub_zero]
    linarith only [hi,hv0,hdist,Nat.cast_nonneg (α := ℝ) (q v),
      Nat.cast_nonneg (α := ℝ) (lengthSum L i v)]
  have heq : (q v:ℝ) - k * ((p v - 1:ℕ):ℝ) = k + s v := by
    unfold s
    rw [Nat.cast_sub hpn,Nat.cast_one]
    ring
  have hroot := rooted_error_bound hu hk L q hm hl he u hcap v j (p v - 1)
  dsimp only at hroot
  rw [heq] at hroot
  have hvj : (lengthSum L v j:ℝ) ≤ u + ((k:ℝ)+s v) + Z :=
    hroot.resolve_left (not_le.mpr (hneg v))
  have ht : (lengthSum L i j:ℝ) ≤ (lengthSum L i v:ℝ) + lengthSum L v j := by
    exact_mod_cast lengthSum_triangle L i v j
  linarith only [hvj,hdist,ht]

#print axioms adjusted_distance


end
end HalfCuts
