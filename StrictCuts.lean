import StrictBundles

/-!
# Strict block cuts and quotient cut edges

Ordered blocks divide the vertex set `Σ i : I, W i`, with four or more blocks.
A half-integral subtour point has tight suffix cuts on each block.
For a union with two or more blocks on each side, the cut weight exceeds `2`.

First, each cut weight of a half-integral subtour point is a natural number.
Thus the cut weight of each such union is `3` or more.
In the simple quotient graph with `bundleMass` equal to `1 / 2`, each such union has `6` or more
edges between `S` and `Sᶜ`.
-/

open scoped BigOperators

namespace TightChain

open Finset FractionalCuts

section HalfIntegralCuts

/-- The internal sum is an integer for a symmetric half-integral matrix with zero diagonal. -/
lemma crossWeight_self_nat {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ}
    (hsym : ∀ u v, x u v = x v u)
    (hdiag : ∀ v, x v v = 0)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (U : Finset V) :
    ∃ n : ℕ, FractionalCuts.crossWeight x U U = n := by
  unfold FractionalCuts.crossWeight
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := exists_nat_two_mul_sum T (fun b => x a b) fun b _ => hhalf a b
    have hsym_sum : (∑ b ∈ T, x b a) = ∑ b ∈ T, x a b :=
      Finset.sum_congr rfl fun b _ => hsym b a
    have hsplit :
        (∑ b ∈ T, ∑ c ∈ insert a T, x b c) =
          (∑ b ∈ T, x b a) + ∑ b ∈ T, ∑ c ∈ T, x b c := by
      simp_rw [Finset.sum_insert ha]
      rw [Finset.sum_add_distrib]
    refine ⟨m + n, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hdiag a, zero_add, hsplit, hsym_sum, hn]
    push_cast
    linarith

/-- Show that each cut weight of a half-integral subtour point is a natural number. -/
theorem cutWeight_nat_of_half_integral {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (U : Finset V) :
    ∃ n : ℕ, FractionalCuts.cutWeight x U = n := by
  obtain ⟨m, hm⟩ := crossWeight_self_nat hx.symm hx.diag_zero hhalf U
  have hc := FractionalCuts.cutWeight_eq_two_mul_card_sub hx.row_sum U
  rw [hm] at hc
  have hnn : 0 ≤ FractionalCuts.cutWeight x U := by
    unfold FractionalCuts.cutWeight FractionalCuts.crossWeight
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hx.nonneg u v
  have hle : m ≤ 2 * U.card := by
    have hleR : (m : ℝ) ≤ ((2 * U.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hleR
  refine ⟨2 * U.card - m, ?_⟩
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  linarith

end HalfIntegralCuts

section BlockCuts

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)]

/-- A strict cut between two groups of blocks has weight three or more. -/
theorem three_le_cutWeight_armUnion [∀ i, DecidableEq (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S))
    {S : Finset I} (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
    3 ≤ FractionalCuts.cutWeight x (armUnion W S) := by
  obtain ⟨n, hn⟩ := cutWeight_nat_of_half_integral hx hhalf (armUnion W S)
  have hgt : 2 < FractionalCuts.cutWeight x (armUnion W S) := hstrict S hS hSc
  rw [hn] at hgt ⊢
  have hlt : 2 < n := by exact_mod_cast hgt
  have hge : 3 ≤ n := by omega
  exact_mod_cast hge

end BlockCuts

section QuotientCuts

open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]

/-- Each quotient edge contributes one half to the cut weight. -/
lemma cutWeight_armUnion_eq_half_card_cutEdges
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hcard : 4 ≤ Fintype.card I)
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S))
    (S : Finset I) :
    FractionalCuts.cutWeight x (armUnion W S) =
      (((S ×ˢ Sᶜ).filter fun p => bundleMass x p.1 p.2 = 1 / 2).card : ℝ) * (1 / 2) := by
  unfold armUnion
  rw [cutWeight_block_set, ← Finset.sum_product']
  have hite :
      (∑ p ∈ S ×ˢ Sᶜ, bundleMass x p.1 p.2) =
        ∑ p ∈ S ×ˢ Sᶜ, if bundleMass x p.1 p.2 = 1 / 2 then (1 / 2 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hne : p.1 ≠ p.2 := fun heq => (Finset.mem_compl.mp hp2) (heq ▸ hp1)
    rcases bundleMass_eq_zero_or_half hcard hx ht hhalf hstrict hne with h0 | h12
    · rw [h0]
      norm_num
    · rw [h12]
      simp
  rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Each strict quotient cut has six or more edges. -/
theorem six_le_card_cutEdges_half_bundleMass
    {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hcard : 4 ≤ Fintype.card I)
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hhalf : ∀ u v, ∃ k : ℕ, 2 * x u v = k)
    (hstrict : ∀ S : Finset I, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      2 < FractionalCuts.cutWeight x (armUnion W S))
    {S : Finset I} (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
    6 ≤ ((S ×ˢ Sᶜ).filter fun p => bundleMass x p.1 p.2 = 1 / 2).card := by
  have hge3 : 3 ≤ FractionalCuts.cutWeight x (armUnion W S) :=
    three_le_cutWeight_armUnion hx hhalf hstrict hS hSc
  rw [cutWeight_armUnion_eq_half_card_cutEdges hcard hx ht hhalf hstrict S] at hge3
  have hcard_real :
      (6 : ℝ) ≤ (((S ×ˢ Sᶜ).filter fun p => bundleMass x p.1 p.2 = 1 / 2).card : ℝ) := by
    linarith
  exact_mod_cast hcard_real

end QuotientCuts

#print axioms cutWeight_nat_of_half_integral
#print axioms three_le_cutWeight_armUnion
#print axioms six_le_card_cutEdges_half_bundleMass

end TightChain
