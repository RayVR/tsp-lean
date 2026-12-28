import TourAmplification.Metric

/-!
# Represent the unordered pairs once

The edge weights and the cut weights use the same scale.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V : Type} [Fintype V]

def Ordered (p : V × V) : Prop := Fintype.equivFin V p.1 < Fintype.equivFin V p.2

instance (p : V × V) : Decidable (Ordered p) := by unfold Ordered; infer_instance

abbrev Pair (V : Type) [Fintype V] := {p : V × V // Ordered p}

def label (x : V → V → ℝ) (e : Pair V) := x e.1.1 e.1.2

theorem different (e : Pair V) : e.1.1 ≠ e.1.2 :=
  fun h => (ne_of_lt e.2) (congrArg (Fintype.equivFin V) h)

theorem half_sum (f : V → V → ℝ) (hs : ∀ u v, f u v = f v u) (hz : ∀ i, f i i = 0) :
    ∑ e : Pair V, f e.1.1 e.1.2 = 1/2 * ∑ i, ∑ j, f i j := by
  let q (i j : V) := if Ordered (i,j) then f i j else 0
  have hq (i j : V) : q i j + q j i = f i j := by
    rcases lt_trichotomy (Fintype.equivFin V i) (Fintype.equivFin V j) with h|h|h
    · simp [q,Ordered,h,not_lt.mpr h.le]
    · have he := (Fintype.equivFin V).injective h
      subst j
      simp [q,Ordered,hz]
    · simp [q,Ordered,h,not_lt.mpr h.le,hs j i]
  have heq : ∑ e : Pair V, f e.1.1 e.1.2 = ∑ i, ∑ j, q i j := by
    rw [← sum_subtype (univ.filter Ordered) (fun p => by simp) (fun p => f p.1 p.2),
      sum_filter,Fintype.sum_prod_type]
  rw [heq]
  have he : ∑ i, ∑ j, f i j = (∑ i, ∑ j, q i j) + ∑ i, ∑ j, q i j := by
    calc
      _ = ∑ i, ∑ j, (q i j + q j i) := by simp_rw [hq]
      _ = _ := by
        simp only [sum_add_distrib]
        exact congrArg _ (sum_comm (f := fun i j => q j i))
  rw [he]
  ring

variable [DecidableEq V] {x c : V → V → ℝ} {s t : V} {d : ℕ}

omit [DecidableEq V] in
theorem value (hx : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0)
    (hc : ∀ i j, c i j = c j i) :
    (∑ e, label x e * label c e) = objective c x := by
  rw [objective_comm]
  exact half_sum (fun i j => x i j * c i j)
    (fun i j => congrArg₂ (· * ·) (hx i j) (hc i j)) (fun i => by simp [hz])

theorem mass_pairs (hx : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0) (f : V → Bool) :
    mass Subtype.val (label x) f = cutWeight x (univ.filter (fun i => f i)) := by
  rw [← objective_delta hx, ← value hx hz (delta_symm _)]
  unfold mass label delta
  exact sum_congr rfl fun e _ => by simp [mul_ite]

theorem pair_data (hx : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0)
    (hp : ∀ i j, 0 ≤ x i j) (hs : NatScaled d x) (he : EvenScaledCuts d x)
    (hc : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j) :
    Data d Subtype.val (label x) (label c) (objective c x) := by
  refine ⟨different,fun _ => hp _ _,fun _ => hn _ _,fun _ => hs _ _,fun f => ?_,
    value hx hz hc⟩
  rw [mass_pairs hx hz]
  exact he _

end
end TourAmplification
