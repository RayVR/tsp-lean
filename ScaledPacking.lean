import IntegralColumns
import IndecomposableTriples

/-!
# Integer tour counts from a hull decomposition

The tour matrix has one row for each ordered pair and one more row for the total.
The entries are zero or one. One denominator bound applies to all input scales.
-/

namespace FractionalCuts
open Finset TourCertificate TSPRealTours TourHull
open scoped BigOperators Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev ListedPoint (r : V) := (points_finite r).toFinset

private theorem listedPoint_mem {r : V} (y : ListedPoint r) :
    y.1 ∈ points r :=
  (points_finite r).mem_toFinset.mp y.property

private def listedTour {r : V} (y : ListedPoint r) : List V :=
  (listedPoint_mem y).2.2.choose

private theorem listedTour_isTour {r : V} (y : ListedPoint r) :
    IsTour r (listedTour y) :=
  (listedPoint_mem y).2.2.choose_spec.1

private theorem listedTour_edge {r : V} (y : ListedPoint r) (u v : V) :
    y.1 u v = (pathEdgeCount u v r (listedTour y) r : ℝ) := by
  rw [← tourEdge_eq_count]
  have h := (listedPoint_mem y).2.2.choose_spec.2 (edgeInd u v) (edgeInd_symm u v)
  change objective (edgeInd u v) y.1 =
    pathCost (edgeInd u v) r (listedTour y) r at h
  exact (CutObjectives.objective_edge_value (listedPoint_mem y).1.symm u v).symm.trans h

private def packingMatrix (r : V) :
    Matrix (Option (V × V)) (ListedPoint r) ℤ
  | none, _ => 1
  | some (u, v), y => if y.1 u v = 1 then 1 else 0

private def packingTarget (q : ℕ) (m : V → V → V → ℕ) :
    Option (V × V) → ℤ
  | none => 3 * q
  | some (u, v) => ∑ l, m u v l

private theorem packingMatrix_edge (r : V) (y : ListedPoint r) (u v : V) :
    packingMatrix r (some (u, v)) y =
      (pathEdgeCount u v r (listedTour y) r : ℤ) := by
  rcases (listedPoint_mem y).2.1 u v with h | h
  · have hc : pathEdgeCount u v r (listedTour y) r = 0 := by
      apply Nat.cast_injective (R := ℝ)
      simpa [← listedTour_edge y u v] using h
    simp [packingMatrix, h, hc]
  · have hc : pathEdgeCount u v r (listedTour y) r = 1 := by
      apply Nat.cast_injective (R := ℝ)
      simpa [← listedTour_edge y u v] using h
    simp [packingMatrix, h, hc]

private def castIntMatrixR {a b : Type} (A : Matrix a b ℤ) : Matrix a b ℝ :=
  A.map ((↑) : ℤ → ℝ)

private def castIntVecR {a : Type} (v : a → ℤ) : a → ℝ :=
  fun i => (v i : ℝ)

private theorem packingMatrix_bound (r : V) :
    ∀ i j, |packingMatrix r i j| ≤ (1 : ℤ) := by
  intro i j
  rcases i with _ | ⟨u, v⟩
  · simp [packingMatrix]
  · simp only [packingMatrix]
    split <;> simp

/-- A tour-hull projection has a packing multiplier bounded only by the vertex count. -/
theorem TripleCounts.bounded_multiplier {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (r : V)
    (hhull : used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) ∈
      convexHull ℝ (points r)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (Fintype.card V ^ 2 + 1).factorial ∧
      Packed r (d * q) (fun a b c => d * m a b c) := by
  have hset : ((points_finite r).toFinset : Set (V → V → ℝ)) = points r :=
    Set.Finite.coe_toFinset _
  have hhull' : used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) ∈
      convexHull ℝ ((points_finite r).toFinset : Set (V → V → ℝ)) := by
    rwa [hset]
  obtain ⟨w₀, hw₀, hsum₀, hcenter₀⟩ := Finset.mem_convexHull'.mp hhull'
  let z₀ : ListedPoint r → ℝ := fun y => (3 * q : ℝ) * w₀ y.1
  have hz₀ : ∀ y, 0 ≤ z₀ y := fun y => mul_nonneg (by positivity) (hw₀ y.1 y.property)
  have hsum : ∑ y : ListedPoint r, w₀ y.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach]
    exact hsum₀
  have heq₀ : castIntMatrixR (packingMatrix r) *ᵥ z₀ =
      castIntVecR (packingTarget q m) := by
    funext row
    rcases row with _ | ⟨u, v⟩
    · simp only [Matrix.mulVec, dotProduct, castIntMatrixR, Matrix.map_apply,
        packingMatrix, Int.cast_one, z₀, castIntVecR, packingTarget, Int.cast_natCast,
        Int.cast_mul, Int.cast_ofNat, one_mul, ← Finset.mul_sum, hsum, mul_one]
    · have hcenter : ∑ y : ListedPoint r, w₀ y.1 * y.1 u v =
          used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) u v := by
        have h := congrFun (congrFun hcenter₀ u) v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq] at h
        rw [← h]
        rw [← Finset.sum_attach (points_finite r).toFinset]
        apply Finset.sum_congr rfl
        intro y _
        rfl
      have hpoint : ∀ y : ListedPoint r,
          (packingMatrix r (some (u, v)) y : ℝ) = y.1 u v := by
        intro y
        rcases (listedPoint_mem y).2.1 u v with h | h
        · simp [packingMatrix, h]
        · simp [packingMatrix, h]
      simp only [Matrix.mulVec, dotProduct, castIntMatrixR, Matrix.map_apply, z₀,
        castIntVecR]
      calc
        ∑ y : ListedPoint r,
            (packingMatrix r (some (u, v)) y : ℝ) * ((3 * q : ℝ) * w₀ y.1) =
            (3 * q : ℝ) * ∑ y : ListedPoint r, w₀ y.1 * y.1 u v := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              rw [hpoint]
              ring
        _ = (3 * q : ℝ) *
            used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) u v := by rw [hcenter]
        _ = (packingTarget q m (some (u, v)) : ℝ) := by
          have hq : (3 * (q : ℝ)) ≠ 0 := by
            have := hm.positive
            positivity
          simp only [used, packingTarget, Int.cast_sum, Int.cast_natCast,
            ← Finset.sum_div]
          field_simp [hq]
  obtain ⟨d,p,hd,hd_bound,hint⟩ := integral_cone_scale
    (packingMatrix r) (packingTarget q m) z₀ hz₀ heq₀ (packingMatrix_bound r)
  have hrow : Fintype.card (Option (V × V)) = Fintype.card V ^ 2 + 1 := by
    simp [Fintype.card_prod, pow_two, add_comm]
  rw [hrow] at hd_bound
  have hsumP : ∑ y, p y = 3 * (d * q) := by
    have h := congrFun hint none
    simp only [Matrix.mulVec, dotProduct, packingMatrix, one_mul, packingTarget,
      Pi.smul_apply, smul_eq_mul] at h
    have h' : ∑ y, p y = d * (3 * q) := by exact_mod_cast h
    simpa [mul_assoc, mul_comm, mul_left_comm] using h'
  have hedgeP (u v : V) :
      ∑ y, p y * pathEdgeCount u v r (listedTour y) r =
        d * ∑ l, m u v l := by
    have h := congrFun hint (some (u, v))
    simp only [Matrix.mulVec, dotProduct, packingMatrix_edge, packingTarget,
      Pi.smul_apply, smul_eq_mul] at h
    have h' : ∑ y, pathEdgeCount u v r (listedTour y) r * p y =
        d * ∑ l, m u v l := by exact_mod_cast h
    simpa [mul_comm] using h'
  let I := Σ y : ListedPoint r, Fin (p y)
  have hcard : Fintype.card I = 3 * (d * q) := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin, hsumP]
  let e : Fin (3 * (d * q)) ≃ I := Fintype.equivOfCardEq (by simpa using hcard.symm)
  refine ⟨d, hd, hd_bound, fun s => listedTour (e s).1, ?_, ?_⟩
  · intro s
    exact listedTour_isTour (e s).1
  · intro u v
    calc
      ∑ s, pathEdgeCount u v r (listedTour (e s).1) r =
          ∑ z : I, pathEdgeCount u v r (listedTour z.1) r := by
            simpa only using
              (e.sum_comp fun z : I => pathEdgeCount u v r (listedTour z.1) r)
      _ = ∑ y, p y * pathEdgeCount u v r (listedTour y) r := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro y _
        simp
      _ = d * ∑ l, m u v l := hedgeP u v
      _ = ∑ l, d * m u v l := by rw [Finset.mul_sum]

/-- Integral triangle counts in the hull admit an exact positive multiplier. -/
theorem TripleWeights.unit_packing {m : V → V → V → ℕ} {U : V → V → V → ℝ} {r : V}
    (hu : TripleWeights U) (hi : ∀ i j l, 3 * U i j l = m i j l)
    (ht : used U ∈ convexHull ℝ (points r)) :
    ∃ k, 0 < k ∧ Packed r k (fun i j l => k * m i j l) := by
  have hm : TripleCounts 1 m := hu.counts (by decide) (by simpa using hi)
  have he : (fun i j l => (m i j l : ℝ) / (3 * (1 : ℕ) : ℝ)) = U := by
    funext i j l
    rw [← hi]
    push_cast
    ring
  obtain ⟨q,hq,_,hp⟩ := hm.bounded_multiplier r (by rw [he]; exact ht)
  exact ⟨q,hq,by simpa only [mul_one] using hp⟩

/-- One factorial multiplier works for each denominator on the fixed vertex set. -/
theorem TripleCounts.uniform_factorial_packing {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (r : V)
    (hhull : used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) ∈
      convexHull ℝ (points r)) :
    let B := (Fintype.card V ^ 2 + 1).factorial
    Packed r (B.factorial * q) (fun a b c => B.factorial * m a b c) := by
  dsimp only
  obtain ⟨d, hd, hdB, hp⟩ := hm.bounded_multiplier r hhull
  have hdvd : d ∣ ((Fintype.card V ^ 2 + 1).factorial).factorial :=
    Nat.dvd_factorial hd hdB
  obtain ⟨e, he⟩ := hdvd
  have hmul := hp.multiply e
  have hed : e * d = ((Fintype.card V ^ 2 + 1).factorial).factorial :=
    (Nat.mul_comm e d).trans he.symm
  simpa only [← Nat.mul_assoc, hed] using hmul

#print axioms TripleCounts.bounded_multiplier
#print axioms TripleCounts.uniform_factorial_packing
end
end FractionalCuts
