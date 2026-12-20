import FiveSchedule
import FiveExpansion

/-!
# Fixed tours from a pentagon schedule

Each pair in the schedule gives one fixed tour for all metrics.
The sum of the tour costs obeys the bound from the exact side counts.
-/

namespace CircuitSwitch

open Finset RailBridge RailMixture TSPRealTours

theorem schedule_tours {I E J W : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype J]
    [Fintype W] [DecidableEq W] [Nontrivial W]
    (C : Equiv.Perm (E × Bool)) (q : J → (I × Fin 5) ≃ (E × Bool)) (M : J → Finset E)
    (hc : ∀ j i k, C (q j (i,k)) = q j (i,k+1)) (hm : ∀ j, Marked (q j) (M j))
    {t : ℕ} (d : Fin (3*t) → J → I → Bool) (F : Fin (3*t) → J → Finset (I × Fin 5))
    (hconn : ∀ a j, Connected (tags (q j)) (sides (d a j) ∪ F a j))
    (hf : ∀ z, (∑ a, ∑ j, sideCopies (q j) (d a j) (F a j) z) = 2*t*Fintype.card J)
    (r : W) (L : E → List W) (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length) :
    ∃ l : Fin (3*t) → J → List W, (∀ a j, IsTour r (l a j)) ∧
      ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ a, ∑ j, pathCost c r (l a j) r) ≤
      (3 * (t : ℝ)) * ((Fintype.card J : ℝ) * ((∑ e, line c (L e)) + 2/3 * portSum r L C c)
        + (∑ j, ∑ e ∈ M j, line c (L e))) := by
  let link (j : J) (z : I × Fin 5) : W × W :=
    (portCity r L (q j z), portCity r L (q j (z.1, z.2 + 1)))
  have hloc (j : J) (z : I × Fin 5) :
      (link j z).1 ∈ L (tags (q j) z).1 ∧ (link j z).2 ∈ L (tags (q j) z).2 :=
    ⟨portCity_mem r L hL _, portCity_mem r L hL _⟩
  have hex (a : Fin (3*t)) (j : J) :=
    fixed_walk r L hcover hL (tags (q j)) (link j) (hloc j) (M j)ᶜ (sides (d a j)) (F a j)
      (fun f => (hm j).side_parity (d a j) (f ∘ portCity r L)) (hconn a j)
  choose l hl hwalk using hex
  refine ⟨l, hl, fun c cs cz ct => ?_⟩
  let w : E × Bool → ℝ := fun z => c (portCity r L z) (portCity r L (C z))
  have hw (j : J) (z : I × Fin 5) : c (link j z).1 (link j z).2 = w (q j z) := by
    simp only [link, w, ← hc j z.1 z.2, Prod.mk.eta]
  have hstep (a : Fin (3*t)) (j : J) :
      pathCost c r (l a j) r ≤
        (∑ e, line c (L e)) + (∑ e ∈ M j, line c (L e)) +
          ∑ z, (sideCopies (q j) (d a j) (F a j) z : ℝ) * w z := by
    have h := hwalk a j c cs cz ct
    rw [compl_compl, add_assoc] at h
    simpa only [hw, sideCopies_price] using h
  have hsum :
      (∑ a, ∑ j, pathCost c r (l a j) r) ≤
        ∑ a : Fin (3*t), ∑ j : J, ((∑ e, line c (L e)) + (∑ e ∈ M j, line c (L e)) +
          ∑ z, (sideCopies (q j) (d a j) (F a j) z : ℝ) * w z) :=
    sum_le_sum fun a _ => sum_le_sum fun j _ => hstep a j
  have hports :
      (∑ a : Fin (3*t), ∑ j : J, ∑ z, (sideCopies (q j) (d a j) (F a j) z : ℝ) * w z) =
        (2 * (t : ℝ) * (Fintype.card J : ℝ)) * portSum r L C c := by
    calc
      (∑ a : Fin (3*t), ∑ j : J, ∑ z, (sideCopies (q j) (d a j) (F a j) z : ℝ) * w z)
          = ∑ a : Fin (3*t), ∑ z, ∑ j : J, (sideCopies (q j) (d a j) (F a j) z : ℝ) * w z := by
            refine sum_congr rfl fun a _ => sum_comm
      _ = ∑ z, ∑ a : Fin (3*t), ∑ j : J, (sideCopies (q j) (d a j) (F a j) z : ℝ) * w z :=
            sum_comm
      _ = ∑ z, ((∑ a : Fin (3*t), ∑ j : J, sideCopies (q j) (d a j) (F a j) z : ℕ) : ℝ) * w z := by
            refine sum_congr rfl fun z _ => ?_
            simp only [Nat.cast_sum, sum_mul]
      _ = ∑ z, ((2 * t * Fintype.card J : ℕ) : ℝ) * w z := by
            refine sum_congr rfl fun z _ => by rw [hf z]
      _ = (2 * (t : ℝ) * (Fintype.card J : ℝ)) * portSum r L C c := by
            rw [← mul_sum]
            simp only [Nat.cast_mul, Nat.cast_ofNat, w, portSum]
  refine hsum.trans (le_of_eq ?_)
  simp only [sum_add_distrib, hports, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

#print axioms schedule_tours

end CircuitSwitch
