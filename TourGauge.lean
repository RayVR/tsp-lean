import SAPrismGauge
import RealTourExchange

/-!
Gauge shifts have a fixed price on tours and feasible fractional points.
-/

namespace TourGauge

open Finset

noncomputable section

/-- A scaled gauge shift changes each tour price by the total vertex potential. -/
theorem tour {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V)
    (c c' : V → V → ℝ) (p : V → ℝ) (a : ℝ)
    (hc : ∀ u v, u ≠ v → c' u v = a * c u v + p u + p v)
    {u : V} {l : List V} (ht : TSPRealTours.IsTour u l) :
    TSPRealTours.pathCost c' u l u =
      a * TSPRealTours.pathCost c u l u + 2 * ∑ i, p i := by
  classical
  have hother : (univ.erase u : Finset V).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ u),card_univ]
    omega
  obtain ⟨v,hvu⟩ := hother
  have huv : u ≠ v := Ne.symm (by simpa using hvu)
  have hpotential := TSPRealTours.tourCost_of_potential
    (fun i j ↦ c' i j - a * c i j) p
    (fun i j hij ↦ by dsimp; rw [hc i j hij]; ring) u v huv l ht
  rw [TSPRealTours.pathCost_sub,TSPRealTours.pathCost_const_mul] at hpotential
  linarith

/-- A scaled gauge shift changes each standard SA price by the total vertex potential. -/
theorem fractional {V : Type*} [Fintype V] [LinearOrder V]
    (c c' : V → V → ℝ) (p : V → ℝ) (a : ℝ)
    (hc : ∀ u v, u ≠ v → c' u v = a * c u v + p u + p v)
    {t : ℕ} {y : Finset (StandardSA.Edge V) → ℝ}
    (hy : StandardSA.Feasible t y) :
    StandardSA.objective c' (StandardSA.projection y) =
      a * StandardSA.objective c (StandardSA.projection y) + 2 * ∑ i, p i := by
  have hg := SAPrismGauge.objective_gauge
    (SALifting.to_signed hy).projection p hc
  have hscale : StandardSA.objective (fun i j ↦ a * c i j)
      (StandardSA.projection y) =
      a * StandardSA.objective c (StandardSA.projection y) := by
    unfold StandardSA.objective
    calc
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (a * c i j) * StandardSA.projection y i j =
        (1 / 2 : ℝ) * (a * ∑ i : V, ∑ j : V,
          c i j * StandardSA.projection y i j) := by
          congr 1
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          ring
      _ = a * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          c i j * StandardSA.projection y i j) := by ring
  calc
    StandardSA.objective c' (StandardSA.projection y) =
        StandardSA.objective c'
          (fun i j ↦ SALifting.orderedMoment y {(i,j)}) :=
      (SALifting.objective_orderedMoment y c').symm
    _ = StandardSA.objective (fun i j ↦ a * c i j)
          (fun i j ↦ SALifting.orderedMoment y {(i,j)}) + 2 * ∑ i, p i := hg
    _ = StandardSA.objective (fun i j ↦ a * c i j)
          (StandardSA.projection y) + 2 * ∑ i, p i := by
      rw [SALifting.objective_orderedMoment]
    _ = a * StandardSA.objective c (StandardSA.projection y) + 2 * ∑ i, p i := by
      rw [hscale]

#print axioms tour
#print axioms fractional

end

end TourGauge
