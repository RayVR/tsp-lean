import TripleCounts
import RationalCone

/-!
# From hull membership to integer tour counts

Rational edge weights in the tour hull have rational convex coefficients.
A common multiple of their denominators gives a list of tours.
-/

namespace FractionalCuts
open Finset TourCertificate TSPRealTours TourHull
open scoped BigOperators Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev TourPoint (r : V) := (points_finite r).toFinset

private theorem listedPoint {r : V} (y : TourPoint r) :
    y.1 ∈ points r := by
  exact (points_finite r).mem_toFinset.mp y.property

private def listedTour {r : V} (y : TourPoint r) : List V :=
  (listedPoint y).2.2.choose

private theorem listedTour_isTour {r : V} (y : TourPoint r) :
    IsTour r (listedTour y) :=
  (listedPoint y).2.2.choose_spec.1

private theorem listedTour_edge {r : V} (y : TourPoint r) (u v : V) :
    y.1 u v = (pathEdgeCount u v r (listedTour y) r : ℝ) := by
  rw [← tourEdge_eq_count]
  have ho := (listedPoint y).2.2.choose_spec.2 (edgeInd u v) (edgeInd_symm u v)
  change objective (edgeInd u v) y.1 =
    pathCost (edgeInd u v) r (listedTour y) r at ho
  exact (CutObjectives.objective_edge_value (listedPoint y).1.symm u v).symm.trans ho

private def coefficientMatrix (r : V) :
    Matrix (Option (V × V)) (TourPoint r) ℚ
  | none, _ => 1
  | some (u, v), y => pathEdgeCount u v r (listedTour y) r

private def coefficientTarget (q : ℕ) (m : V → V → V → ℕ) : Option (V × V) → ℚ
  | none => 1
  | some (u, v) => (∑ l, m u v l) / (3 * q)

private theorem rational_tour_weights {q : ℕ} {m : V → V → V → ℕ}
    (r : V)
    (hhull : used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) ∈
      convexHull ℝ (points r)) :
    ∃ w : TourPoint r → ℚ,
      (∀ y, 0 ≤ w y) ∧
      coefficientMatrix r *ᵥ w = coefficientTarget q m := by
  have hset : ((points_finite r).toFinset : Set (V → V → ℝ)) = points r := by
    exact Set.Finite.coe_toFinset _
  have hhullP : used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) ∈
      convexHull ℝ ((points_finite r).toFinset : Set (V → V → ℝ)) := by
    rwa [hset]
  obtain ⟨wR, hwR, hsumR, hcenterR⟩ := Finset.mem_convexHull'.mp hhullP
  let xR : TourPoint r → ℝ := fun y => wR y.1
  have hxR_nonneg : ∀ y, 0 ≤ xR y := fun y => hwR y.1 y.property
  have hsum_sub : ∑ y : TourPoint r, xR y = 1 := by
    change ∑ y : TourPoint r, wR y.1 = 1
    rw [univ_eq_attach, sum_attach]
    exact hsumR
  have hcenter_apply (u v : V) :
      ∑ y : TourPoint r, xR y * (pathEdgeCount u v r (listedTour y) r : ℝ) =
        used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) u v := by
    have h := congrFun (congrFun hcenterR u) v
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul, id_eq] at h
    rw [← h]
    rw [← sum_attach (points_finite r).toFinset]
    apply sum_congr rfl
    intro y hy
    rw [← listedTour_edge y u v]
  let G : Matrix (TourPoint r) (TourPoint r) ℚ := fun i j => if i = j then -1 else 0
  let bG : TourPoint r → ℚ := fun _ => 0
  have hreal : ∃ x : TourPoint r → ℝ,
      RationalOrbit.castMatrix (coefficientMatrix r) *ᵥ x =
          RationalOrbit.castVec (coefficientTarget q m) ∧
        ∀ y, (RationalOrbit.castMatrix G *ᵥ x) y ≤ (bG y : ℝ) := by
    refine ⟨xR, ?_, ?_⟩
    · funext row
      rcases row with _ | ⟨u, v⟩
      · simp only [Matrix.mulVec, dotProduct, RationalOrbit.castMatrix,
          Matrix.map_apply, coefficientMatrix, Rat.cast_one, coefficientTarget,
          RationalOrbit.castVec]
        simpa using hsum_sub
      · simp only [Matrix.mulVec, dotProduct, RationalOrbit.castMatrix,
          Matrix.map_apply, coefficientMatrix, Rat.cast_natCast, coefficientTarget,
          RationalOrbit.castVec]
        rw [Rat.cast_div]
        simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat]
        calc
          (∑ y : TourPoint r,
              (pathEdgeCount u v r (listedTour y) r : ℝ) * xR y) =
              ∑ y : TourPoint r,
                xR y * (pathEdgeCount u v r (listedTour y) r : ℝ) := by
                  apply sum_congr rfl
                  intro y hy
                  ring
          _ = used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) u v :=
            hcenter_apply u v
          _ = ((∑ l, m u v l : ℕ) : ℝ) / (3 * (q : ℝ)) := by
            simp only [used, ← sum_div, ← Nat.cast_sum]
    · intro y
      dsimp only [G, bG]
      simp only [Matrix.mulVec, dotProduct, RationalOrbit.castMatrix, Matrix.map_apply,
        Rat.cast_neg, Rat.cast_one, Rat.cast_zero]
      calc
        (∑ x : TourPoint r, ((if y = x then -1 else 0 : ℚ) : ℝ) * xR x) =
            -xR y := by
              rw [Fintype.sum_eq_single y]
              · simp
              · intro x hxy
                simp [hxy, Ne.symm hxy]
        _ ≤ 0 := neg_nonpos.mpr (hxR_nonneg y)
  obtain ⟨w, hwEq, hwNonneg⟩ := RationalCone.exists_rat_mulVec_eq_and_le
    (coefficientMatrix r) (coefficientTarget q m) G bG hreal
  refine ⟨w, ?_, hwEq⟩
  intro y
  have := hwNonneg y
  simpa [G, bG, Matrix.mulVec, dotProduct] using this

theorem TripleCounts.scaled_packing {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (r : V)
    (hhull : used (fun a b c => (m a b c : ℝ) / (3 * q : ℝ)) ∈
      convexHull ℝ (points r)) :
    ∃ t : ℕ, 0 < t ∧ Packed r (t * q) (fun a b c => t * m a b c) := by
  obtain ⟨w, hw, hwEq⟩ := rational_tour_weights r hhull
  obtain ⟨t,ht,hw'⟩ := nonnegative_multiples w hw
  choose d hd using hw'
  have hsumQ : ∑ y, w y = 1 := by
    have h := congrFun hwEq none
    simpa [coefficientMatrix, coefficientTarget, Matrix.mulVec, dotProduct] using h
  have hedgeQ (u v : V) :
      ∑ y, (pathEdgeCount u v r (listedTour y) r : ℚ) * w y =
        (∑ l, m u v l : ℚ) / (3 * q) := by
    have h := congrFun hwEq (some (u, v))
    simpa [coefficientMatrix, coefficientTarget, Matrix.mulVec, dotProduct] using h
  have hscaled (y : TourPoint r) : (d y : ℚ) = (t : ℚ) * w y := (hd y).symm
  have hsumN : ∑ y, d y = t := by
    apply Nat.cast_injective (R := ℚ)
    simp only [Nat.cast_sum,hscaled,← mul_sum,hsumQ,mul_one]
  have hedgeN (u v : V) :
      ∑ y, (3 * q * d y) * pathEdgeCount u v r (listedTour y) r =
        t * ∑ l, m u v l := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    calc
      (∑ y, ((3 : ℚ) * q * d y) *
          pathEdgeCount u v r (listedTour y) r) =
          (3 : ℚ) * q * t *
            ∑ y, (pathEdgeCount u v r (listedTour y) r : ℚ) * w y := by
              rw [mul_sum]
              apply sum_congr rfl
              intro y hy
              rw [hscaled]
              ring
      _ = (t : ℚ) * ∑ l, (m u v l : ℚ) := by
        rw [hedgeQ]
        have hq : (3 * (q : ℚ)) ≠ 0 := by
          have : 0 < q := hm.positive
          positivity
        field_simp [hq]
        ring
  let I := Σ y : TourPoint r, Fin (3 * q * d y)
  have hcard : Fintype.card I = 3 * (t * q) := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    calc
      (∑ y, 3 * q * d y) =
          3 * q * ∑ y, d y := by rw [mul_sum]
      _ = 3 * (t * q) := by rw [hsumN]; ac_rfl
  let e : Fin (3 * (t * q)) ≃ I :=
    Fintype.equivOfCardEq (by simpa using hcard.symm)
  refine ⟨t, ht, fun s => listedTour (e s).1, ?_, ?_⟩
  · intro s
    exact listedTour_isTour (e s).1
  · intro u v
    calc
      (∑ s, pathEdgeCount u v r (listedTour (e s).1) r) =
          ∑ z : I, pathEdgeCount u v r (listedTour z.1) r := by
            simpa only using
              (e.sum_comp fun z : I => pathEdgeCount u v r (listedTour z.1) r)
      _ = ∑ y, (3 * q * d y) *
          pathEdgeCount u v r (listedTour y) r := by
            rw [Fintype.sum_sigma]
            apply sum_congr rfl
            intro y hy
            simp
      _ = t * ∑ l, m u v l := hedgeN u v
      _ = ∑ l, t * m u v l := by rw [mul_sum]

#print axioms TripleCounts.scaled_packing

end
end FractionalCuts
