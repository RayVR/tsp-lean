import CommonCeiling
import UpperResidues

/-!
# Ceiling price parity

At the largest reduced split count, the ceiling prices include even and odd values.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two parities occur at the largest reduced split count. -/
theorem minimal_top_ceiling_mixed
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (hprev : Denominator (k - 1) (used U))
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (g : ℕ) (hgk : g < k)
    (hgap : L.card + (∑ i, q i) + g =
      k * ((L.card + ∑ i, q i) ⌈/⌉ k))
    (hrem : 5 * k < L.card + ∑ i, q i % k)
    (htop : L.card + 2 = 3 * g)
    (hbad : objective (fun i j ↦
      (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ)) :
    ∃ i j, (q i ⌈/⌉ k) % 2 ≠ (q j ⌈/⌉ k) % 2 := by
  let p := fun i ↦ q i ⌈/⌉ k
  have hsmall : L.card < 3 * g := by omega
  obtain ⟨_, _, hsum, hprice, _⟩ :=
    top_split_ceiling hu hk r L q hm hl he g hgk hgap hrem htop.ge hsmall hbad
  change (∑ i, p i) + 3 = _ at hsum
  change ∀ i j, p i + p j ≤ _ at hprice
  by_contra hmix
  push_neg at hmix
  have hp (i j : V) : Even (p i + p j) := by
    apply Nat.even_add.mpr
    rw [Nat.even_iff, Nat.even_iff, hmix i j]
  have hshort : k * (∑ i, p i) < k + ∑ i, q i := by
    rw [← hsum, mul_add] at hgap
    omega
  obtain ⟨I, _, ⟨i, hi⟩, hneg, _⟩ := common_price_neighbors hu hn hk hprev L q p
    (fun S hS => (hm S hS).1.proper) he hshort hp hprice hsum hbad
  exact (not_le_of_gt (hneg i hi))
    ((ceilDiv_le_iff_le_mul (show 0 < k by omega)).mp le_rfl)

#print axioms minimal_top_ceiling_mixed

end

end HalfCuts
