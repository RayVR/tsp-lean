import MultiEvent
import TriangleSchedules
import RailMultiplicity

/-!
# Walks from matched paths with local changes

Each matching has N copies. Each matched rail saves two uses of each step.
The change at each end replaces two edges of a triangle with the opposite edge.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
  {R : Equiv.Perm (I × Bool)} {K : I → List V} {r : V}
  {x : V → V → ℝ} {k N t : ℕ}

/-- The same edge bounds hold for serial and simultaneous changes. -/
theorem strict_packing_of_cover
    (hcover : ∀ v, ∃ i, v ∈ K i) (hL : ∀ i, 2 ≤ (K i).length)
    (hx : SubtourFeasible x)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (K i)) + portSum r K R c / 2)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (D : Fin (3 * k) → Finset I) (hD : ∀ j, Matching R (D j))
    (hcount : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hN : t ≤ N) (hsched : ∀ j, HasSchedule R (fun i => (K i).length - 1) (D j) N t) :
    WalkPacking x (3 * k * N) (2 * ((2 * k * N - k * t : ℕ) : ℝ)) := by
  classical
  unfold HasSchedule at hsched
  choose σ hvalid hone hjoin using hsched
  let e : Fin (3 * k * N) ≃ Fin (3 * k) × Fin N := finProdFinEquiv.symm
  let event := fun q => σ (e q).1 (e q).2
  let a := fun q => multiBase (D (e q).1) (event q)
  let b := fun q => multiCap R (D (e q).1) (event q)
  let d := fun q (w : RailEdge K) => scheduledStep (D (e q).1) (event q w.1) w.1 w.2
  have hle := Nat.mul_le_mul_left (2 * k) hN
  apply walk_budget_of_steps hcover (fun i => Nat.le_of_succ_le (hL i)) hx hv a b d
  · intro w
    calc
      _ = ∑ js : Fin (3 * k) × Fin N,
            scheduledStep (D js.1) (σ js.1 js.2 w.1) w.1 w.2 :=
        e.sum_comp (fun js => scheduledStep (D js.1) (σ js.1 js.2 w.1) w.1 w.2)
      _ ≤ 2 * (2 * k * N - k * t) := by
        rw [Fintype.sum_prod_type]
        simp_rw [fun j => scheduledStep_sum _ (σ j) (hone j) w.1 w.2]
        rw [matching_cover_sum (hcount w.1),Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        rw [show k * (2*N) = 2*k*N by ring, show k * (2*t) = 2*k*t by ring, ← mul_assoc 2 k t]
        omega
  · intro p
    calc
      _ = ∑ js : Fin (3 * k) × Fin N, multiCap R (D js.1) (σ js.1 js.2) p :=
        e.sum_comp (fun js => multiCap R (D js.1) (σ js.1 js.2) p)
      _ ≤ 2 * k * N - k * t := by
        rw [Fintype.sum_prod_type]
        unfold multiCap
        simp_rw [fun j => scheduledCap_sum hR htri (hD j) (σ j) (hvalid j) (hone j) p]
        rw [matching_cover_sum (hcount (R (R p)).1), Nat.mul_sub_left_distrib, mul_assoc 2 k t]
        rw [mul_assoc 2 k t] at hle
        omega
  · intro q
    exact multi_event_even hR htri _ (hD _) (event q) (hvalid (e q).1 (e q).2)
  · intro q w
    exact scheduledStep_parity _ (hvalid (e q).1 (e q).2 w.1) w.1 w.2
  · intro q w
    exact scheduledStep_pos _ (hvalid (e q).1 (e q).2 w.1) w.1 w.2
  · intro q w v h he hf
    rcases w with ⟨i,s⟩
    rcases v with ⟨j,t⟩
    change i = j at h
    subst j
    have hst := scheduledStep_unique_zero _ (hvalid (e q).1 (e q).2 i) s t he hf
    rw [hst]
  · intro q
    exact multi_event_connected hR htri _ (hD _) (event q)
      (hvalid (e q).1 (e q).2) (hjoin (e q).1 (e q).2)

#print axioms strict_packing_of_cover

end

end RailBridge.Subdivision
