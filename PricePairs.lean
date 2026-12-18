import IntervalDiameter
import MatchedTour
import PriceBalance
import LeafThresholds

/-!
# Residual price pairs

The interval diameter and the tree triangle inequality bound three residual
pair types.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- Each threshold price changes the scaled length by less than one period. -/
theorem threshold_radius {k a : ℕ} (hk : 0 < k) (ha : a < k) (q : V → ℕ) (i : V) :
    q i < k * thresholdPrice k q a i + k ∧ k * thresholdPrice k q a i < q i + k := by
  let t := q i % (2 * k)
  have ht : t < 2 * k := Nat.mod_lt _ (by omega)
  have hq : t + 2 * k * (q i / (2 * k)) = q i := Nat.mod_add_div _ _
  have hu : k * thresholdPrice k q a i = 2 * k * (q i / (2 * k)) +
      (if a < t then k else 0) + (if 2 * k ≤ t + a then k else 0) := by
    change k * (2 * (q i / (2 * k)) +
      ((if a < t then 1 else 0) + if 2*k ≤ t + a then 1 else 0)) = _
    split_ifs <;> ring
  split_ifs at hu <;> omega

omit [Fintype V] [DecidableEq V] in
private theorem residual_le_of_total_le {k r : ℕ} (hk : 0 < k)
    (D : V → V → ℕ) (q p : V → ℕ) (f : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j))
    (hp : ∀ i j, Even (p i + p j))
    (hprice : ∀ i j,
      2 * armPrice k q D i j = p i + p j + 2 * f i j)
    {i j : V} (h : D i j + q i + q j ≤ k * (p i + p j) + 2 * k * r) :
    f i j ≤ r := by
  obtain ⟨d, hd⟩ := he i j
  obtain ⟨t, ht⟩ := hp i j
  have hcost : d ≤ k * (t + r) := by
    rw [hd, ht] at h
    simp only [Nat.mul_add, Nat.add_mul, two_mul] at h ⊢
    omega
  have hceil : d ⌈/⌉ k ≤ t + r := by
    apply (ceilDiv_le_iff_le_mul hk).mpr
    simpa [Nat.mul_add, Nat.mul_comm] using hcost
  have hC : armPrice k q D i j ≤ t + r := by
    simp [armPrice, hd, ← two_mul]
    exact hceil
  have hpij := hprice i j
  rw [ht] at hpij
  omega

/-- The interval bound and the tree triangle inequality control three pair types. -/
theorem price_pair_bounds (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V))
    (q p : V → ℕ) (f : V → V → ℕ)
    (hfs : ∀ i j, f i j = f j i)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x →
      1 < objective (fun i j ↦ (f i j : ℝ)) x)
    (u : ℕ) (hu_lt : u < k)
    (hsum : k * (∑ v, p v) = (∑ v, q v) + u)
    (hclose : ∀ i, q i ≤ k * p i + k ∧ k * p i ≤ q i + k)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hp : ∀ i j, Even (p i + p j))
    (hprice : ∀ i j,
      2 * armPrice k q (lengthSum L) i j = p i + p j + 2 * f i j) :
    let P := (univ : Finset V).filter fun v ↦ k * p v < q v
    (∀ i ∈ P, ∀ j ∉ P, f i j ≤ 1) ∧
    (∀ i ∉ P, ∀ j ∉ P, ∀ a ∈ P,
      f a i = 0 → f a j = 0 → f i j = 0) ∧
    (∀ i ∈ P, ∀ j ∈ P, ∀ a,
      f i a = 0 → f j a = 0 → f i j ≤ 1) := by
  let P := (univ : Finset V).filter fun v ↦ k * p v < q v
  let b := fun i ↦ k * p i
  have hsum' : (∑ v, b v) = (∑ v, q v) + u := by
    unfold b
    rw [← mul_sum, hsum]
  have hz : ∀ i j, f i j = 0 →
      lengthSum L i j + q i + q j ≤ b i + b j := by
    intro i j hfij
    have ht := arm_total hk q (lengthSum L) i j (he i j)
    rw [mul_comm 2 k,mul_assoc,hprice,hfij,mul_zero,add_zero,mul_add] at ht
    unfold b
    omega
  have hdiam (z i j : V) :=
    interval_diameter hu hn L q b f hfs hcost hlow hz u hsum' z i j
  have hcross : ∀ i ∈ P, ∀ j ∉ P, f i j ≤ 1 := by
    intro i hi j hj
    have hi' : k * p i < q i := (mem_filter.mp hi).2
    have hj' : q j ≤ k * p j := by
      exact Nat.le_of_not_gt fun h ↦
        hj (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hd := hdiam j i j
    dsimp only [b] at hd
    rw [Nat.max_eq_left (le_of_lt hi'), Nat.min_eq_right (le_of_lt hi'),
      Nat.max_eq_right hj', Nat.min_eq_left hj'] at hd
    have htotal : lengthSum L i j + q i + q j ≤
        k * (p i + p j) + 2 * k := by
      rw [Nat.mul_add]
      split at hd <;> omega
    exact residual_le_of_total_le (r := 1) hk (lengthSum L) q p f he hp hprice
      (by simpa using htotal)
  have hcomp : ∀ i ∉ P, ∀ j ∉ P, ∀ a ∈ P,
      f a i = 0 → f a j = 0 → f i j = 0 := by
    intro i _ j _ a ha hai haj
    have ha' : k * p a < q a := (mem_filter.mp ha).2
    have hi := hz a i hai
    have hj := hz a j haj
    dsimp only [b] at hi hj
    have htri := lengthSum_triangle L i a j
    rw [length_symm L a i] at hi
    have htotal : lengthSum L i j + q i + q j ≤ k * (p i + p j) := by
      rw [Nat.mul_add]
      omega
    exact Nat.eq_zero_of_le_zero
      (residual_le_of_total_le hk (lengthSum L) q p f he hp hprice htotal)
  have hinside : ∀ i ∈ P, ∀ j ∈ P, ∀ a,
      f i a = 0 → f j a = 0 → f i j ≤ 1 := by
    intro i _ j _ a hia hja
    have hi := hz i a hia
    have hj := hz j a hja
    dsimp only [b] at hi hj
    have htri := lengthSum_triangle L i a j
    rw [length_symm L j a] at hj
    have ha := (hclose a).2
    have htotal : lengthSum L i j + q i + q j ≤
        k * (p i + p j) + 2 * k := by
      rw [Nat.mul_add]
      omega
    exact residual_le_of_total_le (r := 1) hk (lengthSum L) q p f he hp hprice
      (by simpa using htotal)
  exact ⟨hcross, hcomp, hinside⟩

#print axioms threshold_radius
#print axioms price_pair_bounds

/-- The number of positive adjustments differs from half the number of vertices. -/
theorem no_balance (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (L : Multiset (Finset V)) (q p : V → ℕ)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (hf : objective (fun i j => (f i j:ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x → 1 < objective (fun i j => (f i j:ℝ)) x)
    (u : ℕ) (hu_lt : u < k) (hsum : k*(∑ v, p v) = (∑ v, q v) + u)
    (hclose : ∀ i, q i ≤ k * p i + k ∧ k * p i ≤ q i + k)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hp : ∀ i j, Even (p i + p j))
    (hprice : ∀ i j, 2 * armPrice k q (lengthSum L) i j = p i + p j + 2 * f i j) :
    2 * (univ.filter fun i => k * p i < q i).card ≠ Fintype.card V := by
  intro heq
  let P := univ.filter fun i => k * p i < q i
  have hpos (i : V) (hi : i ∈ P) (j : V) (hj : j ∈ P) (_ : i ≠ j) : 0 < f i j := by
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have ht := arm_total hk q (lengthSum L) i j (he i j)
    rw [mul_comm 2 k,mul_assoc,hprice,mul_add,mul_add] at ht
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,mul_zero] at ht
    omega
  obtain ⟨hm,hM,e,hem,hcon⟩ := price_balance hu hn f hfs hf hlow P heq hpos
  obtain ⟨hPN,hNN,hPP⟩ := price_pair_bounds hu hn hk L q p f hfs hf hlow u hu_lt
    hsum hclose he hp hprice
  let n (i : ↑P) := (e i).val
  let R (i j : ↑P) := f (n i) j.val = 0
  have hmem (i : ↑P) : n i ∉ P := mem_compl.mp (e i).property
  have hr (i : ↑P) : R i i := (hfs _ _).trans (hem i)
  have hv : Fintype.card V = 2 * Fintype.card ↑P := by
    rw [Fintype.card_coe]
    exact heq.symm
  have hn' : Function.Injective n := fun _ _ h => e.injective (Subtype.ext h)
  have hd (i j : ↑P) : i.val ≠ n j := fun h => hmem j (h ▸ i.property)
  obtain ⟨y,hy,hval⟩ := matched_tour hn hv Subtype.val n Subtype.val_injective hn' hd f hfs R hr
    (fun _ _ h => h) (fun i j => hPN i.val i.property (n j) (hmem j))
    (fun i j a hi hj => hPP _ i.property _ j.property (n a) ((hfs _ _).trans hi) ((hfs _ _).trans hj))
    (fun i j a hi hj => hNN _ (hmem i) _ (hmem j) _ a.property ((hfs _ _).trans hi) ((hfs _ _).trans hj))
    (by simpa using hm) (by simpa using hM) hcon
  exact not_lt_of_ge hval (hlow y hy)

#print axioms no_balance

end

end HalfCuts
