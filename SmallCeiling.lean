import ArmResidue
import LegCharge

/-!
# Small ceiling prices

A small total complementary residue fixes the ceiling-price sum. It also
makes every pair of ceiling prices valid for the arm cost.
-/

namespace HalfCuts

open Finset

noncomputable section

/-- A ceiling product adds the distance to the next multiple. -/
theorem ceiling_product {k n : ℕ} (hk : 0 < k) :
    k * (n ⌈/⌉ k) = n + residueCharge k n := by
  have hdiv := Nat.mod_add_div n k
  have hrem_lt := Nat.mod_lt n hk
  have hlower : n ≤ k * (n ⌈/⌉ k) :=
    (ceilDiv_le_iff_le_mul hk).mp le_rfl
  by_cases hd : k ∣ n
  · have hrem : n % k = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hceil : n ⌈/⌉ k = n / k := by
      apply le_antisymm
      · apply (ceilDiv_le_iff_le_mul hk).mpr
        omega
      · apply Nat.le_of_not_gt
        intro hlt
        have hmul := (Nat.mul_lt_mul_left hk).mpr hlt
        omega
    rw [hceil, residueCharge, if_pos hd]
    omega
  · have hrem : 0 < n % k := by
      rw [Nat.pos_iff_ne_zero]
      exact fun h ↦ hd (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hceil : n ⌈/⌉ k = n / k + 1 := by
      apply le_antisymm
      · apply (ceilDiv_le_iff_le_mul hk).mpr
        rw [Nat.mul_add]
        omega
      · apply Nat.le_of_not_lt
        intro hlt
        have hle : n ⌈/⌉ k ≤ n / k := by omega
        have hmul := Nat.mul_le_mul_left k hle
        omega
    rw [hceil, residueCharge, if_neg hd, Nat.mul_add]
    omega

private theorem residueCharge_lt {k : ℕ} (hk : 0 < k) (n : ℕ) :
    residueCharge k n < k := by
  by_cases hd : k ∣ n
  · simp [residueCharge, hd, hk]
  · have hrem := Nat.mod_lt n hk
    have hpos : 0 < n % k := by
      rw [Nat.pos_iff_ne_zero]
      exact fun h ↦ hd (Nat.dvd_iff_mod_eq_zero.mpr h)
    simp only [residueCharge, if_neg hd]
    omega

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Pairwise complementary residues validate all ceiling-price pairs. -/
theorem ceiling_pair_valid {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hpair : ∀ i j, i ≠ j →
      residueCharge k (q i) + residueCharge k (q j) < k) :
    ∀ i j, q i ⌈/⌉ k + q j ⌈/⌉ k ≤
      2 * armPrice k q (lengthSum L) i j := by
  intro i j
  let p := fun v ↦ q v ⌈/⌉ k
  let b := fun v ↦ residueCharge k (q v)
  change p i + p j ≤ 2 * armPrice k q (lengthSum L) i j
  have hq (v : V) : k * p v = q v + b v := ceiling_product hk
  have ht := arm_total hk q (lengthSum L) i j (he i j)
  change _ = 2 * k * armPrice k q (lengthSum L) i j at ht
  rw [mul_assoc] at ht
  by_cases hij : i = j
  · subst j
    have hbi : b i < k := residueCharge_lt hk (q i)
    have hp : p i ≤ armPrice k q (lengthSum L) i i := by
      by_contra h
      have hmul := Nat.mul_le_mul_left k
        (show armPrice k q (lengthSum L) i i + 1 ≤ p i by omega)
      rw [Nat.mul_add, hq, mul_one] at hmul
      omega
    omega
  · have hb := hpair i j hij
    change b i + b j < k at hb
    by_contra h
    have hmul := Nat.mul_le_mul_left k
      (show 2 * armPrice k q (lengthSum L) i j + 1 ≤ p i + p j by omega)
    rw [Nat.mul_add, Nat.mul_add, mul_one, hq, hq, mul_left_comm k 2] at hmul
    omega

/-- Three periods of split gap determine the ceiling-price sum. -/
theorem small_ceiling {k : ℕ} (hk : 2 ≤ k)
    (q : V → ℕ) (L : Multiset (Finset V)) (g : ℕ)
    (hgap : L.card + (∑ i, q i) + g =
      k * ((L.card + ∑ i, q i) ⌈/⌉ k))
    (hg : g < k) (h3 : 3 * k ≤ L.card + g) (hsmall : L.card < 3 * g)
    (hrho : (∑ i, residueCharge k (q i)) < k)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j)) :
    let M := (L.card + ∑ i, q i) ⌈/⌉ k
    let p := fun i ↦ q i ⌈/⌉ k
    (∑ i, p i) + 3 = M ∧
      (∑ i, residueCharge k (q i)) + 3 * k = L.card + g ∧
      ∀ i j, p i + p j ≤ 2 * armPrice k q (lengthSum L) i j := by
  let M := (L.card + ∑ i, q i) ⌈/⌉ k
  let p := fun i ↦ q i ⌈/⌉ k
  let rho := ∑ i, residueCharge k (q i)
  change rho < k at hrho
  change L.card + (∑ i, q i) + g = k * M at hgap
  have htotal : k * (∑ i, p i) = (∑ i, q i) + rho := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ ceiling_product (by omega : 0 < k)
  have hsum : (∑ i, p i) + 3 = M := by
    have heq : k * (∑ i, p i) + L.card + g = k * M + rho := by
      omega
    apply le_antisymm
    · by_contra h
      have hm : M ≤ (∑ i, p i) + 2 := by omega
      have hmul := Nat.mul_le_mul_left k hm
      norm_num [Nat.mul_add] at hmul
      omega
    · by_contra h
      have hm : (∑ i, p i) + 4 ≤ M := by omega
      have hmul := Nat.mul_le_mul_left k hm
      norm_num [Nat.mul_add] at hmul
      omega
  have hrhoeq : rho + 3 * k = L.card + g := by
    rw [← hsum, Nat.mul_add, htotal] at hgap
    omega
  have hpair : ∀ i j, i ≠ j →
      residueCharge k (q i) + residueCharge k (q j) < k := by
    intro i j hij
    have hle : residueCharge k (q i) + residueCharge k (q j) ≤ rho := by
      have hs := sum_le_sum_of_subset (s := ({i, j} : Finset V)) (subset_univ _)
        (f := fun v ↦ residueCharge k (q v))
      rw [sum_pair hij] at hs
      exact hs
    exact hle.trans_lt hrho
  exact ⟨hsum, hrhoeq,
    ceiling_pair_valid (by omega : 0 < k) q L he hpair⟩

#print axioms ceiling_product
#print axioms ceiling_pair_valid
#print axioms small_ceiling

end

end HalfCuts
