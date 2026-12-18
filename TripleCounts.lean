import TripleWeights
import TourCertificate

/-!
# Integer counts for the tour decomposition problem

A triple has the same multiplicity in each of its six orders.
An unordered triple of multiplicity one contributes one copy of each edge.
The degree of each vertex in the resulting multigraph is two times the number of tours.
-/

namespace FractionalCuts
open Finset TourCertificate TSPRealTours
noncomputable section

variable {V : Type} [Fintype V]

/-- A finite nonnegative rational family has a positive scale with natural entries. -/
theorem nonnegative_multiples {ι : Type} [Finite ι] (z : ι → ℚ) (hz : ∀ i, 0 ≤ z i) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, ∃ m : ℕ, (q : ℚ) * z i = m := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  refine ⟨b.val.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero b.property),fun i => ?_⟩
  obtain ⟨m,hm⟩ := hb i
  refine ⟨m.natAbs,?_⟩
  have he : (m:ℚ) = (b.val:ℚ) * z i := by simpa [zsmul_eq_mul] using hm
  simpa only [abs_mul,abs_of_nonneg (hz i),Int.cast_natAbs,Int.cast_abs] using congrArg abs he.symm

/-- The integer constraints for denominator `q`. -/
structure TripleCounts (q : ℕ) (m : V → V → V → ℕ) : Prop where
  positive : 0 < q
  arms : ∀ i j l, m i j l = m i l j
  centers : ∀ i j l, m i j l = m j i l
  diag : ∀ i j, m i j j = 0
  degree : ∀ i, ∑ j, ∑ l, m i j l = 6 * q
  sparse : ∀ A : Finset V, 2 ≤ A.card → A ≠ univ →
    (∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, m i j l) ≤ 6 * q * (A.card - 2)

variable {U : V → V → V → ℝ} {q : ℕ} {m : V → V → V → ℕ}

theorem TripleWeights.counts (hu : TripleWeights U) (hq : 0 < q)
    (h : ∀ i j l, 3 * (q:ℝ) * U i j l = m i j l) : TripleCounts q m := by
  refine ⟨hq,?_,?_,?_,?_,?_⟩
  · intro i j l
    apply Nat.cast_injective (R := ℝ)
    rw [← h,hu.arms, h]
  · intro i j l
    apply Nat.cast_injective (R := ℝ)
    rw [← h,hu.centers,h]
  · intro i j
    apply Nat.cast_injective (R := ℝ)
    rw [← h,hu.diag,mul_zero,Nat.cast_zero]
  · intro i
    apply Nat.cast_injective (R := ℝ)
    have hd := hu.degree i
    unfold used at hd
    simp only [Nat.cast_sum,← h,← mul_sum,hd,Nat.cast_mul,Nat.cast_ofNat]
    ring
  intro A ha hp
  have hl := mul_le_mul_of_nonneg_left (hu.sparse A ha hp) (by positivity : 0 ≤ 3 * (q:ℝ))
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_sum,← h,← mul_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub ha]
  unfold tripleMass at hl
  linarith

theorem TripleCounts.weights (hm : TripleCounts q m) :
    TripleWeights (fun i j l => (m i j l : ℝ) / (3 * q)) := by
  have hq := hm.positive
  refine ⟨fun i j l => by positivity,?_,?_,?_,?_,?_⟩
  · intro i j l
    rw [hm.arms]
  · intro i j l
    rw [hm.centers]
  · intro i j
    simp [hm.diag]
  · intro i
    simp only [used,← sum_div,← Nat.cast_sum,hm.degree,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  intro A ha hp
  have hl := Nat.cast_le (α := ℝ) |>.mpr (hm.sparse A ha hp)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha] at hl
  simp only [Nat.cast_ofNat] at hl
  simp only [tripleMass,← sum_div,← Nat.cast_sum]
  rw [div_le_iff₀ (by positivity)]
  linarith

variable [DecidableEq V]

/-- The `3q` tours must use all copies of each edge. -/
def Packed (r : V) (q : ℕ) (m : V → V → V → ℕ) : Prop :=
  ∃ t : Fin (3*q) → List V, (∀ s, IsTour r (t s)) ∧
    ∀ i j, ∑ s, pathEdgeCount i j r (t s) r = ∑ l, m i j l

theorem Packed.in_hull (hn : 3 ≤ Fintype.card V) {r : V} (hp : Packed r q m)
    (hq : 0 < q) (h : ∀ i j l, 3 * (q:ℝ) * U i j l = m i j l) :
    used U ∈ convexHull ℝ (TourHull.points r) := by
  obtain ⟨t,ht,hcount⟩ := hp
  refine mem_convexHull_of_scaled_tours hn r (3*q) (by omega) (fun _ => 1) t ht (by simp) ?_
  intro i j
  simp only [Nat.cast_one,one_mul,tourEdge_eq_count,← Nat.cast_sum,hcount]
  simp only [Nat.cast_mul,Nat.cast_ofNat,used,mul_sum,h,Nat.cast_sum]

/-- The packing assertion covers each positive denominator. -/
def TriplePacking (r : V) : Prop :=
  ∀ (q : ℕ) (m : V → V → V → ℕ), TripleCounts q m → Packed r q m

theorem TriplePacking.rational_hull {r : V} (h : TriplePacking r)
    (hn : 3 ≤ Fintype.card V) (hu : TripleWeights U)
    (hr : ∃ q : ℕ, 0 < q ∧ ∀ a b c, ∃ n : ℕ, 3 * (q:ℝ) * U a b c = n) :
    used U ∈ convexHull ℝ (TourHull.points r) := by
  obtain ⟨q,hq,hc⟩ := hr
  choose m hm using hc
  exact (h q m (hu.counts hq hm)).in_hull hn hq hm

#print axioms TripleWeights.counts
#print axioms TripleCounts.weights
#print axioms TriplePacking.rational_hull
end
end FractionalCuts
