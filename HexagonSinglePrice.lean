import HexagonPrices

/-!
# Price of a single edge

For a single edge, each heavy side has mean load at most `3/4`.
Each light side has mean load `1/2`.
-/

namespace Hexagon

open Finset

private lemma light_pair_sum (x b : Bool) :
    (∑ t : Bool, ∑ _z : Bool, lightCount 1 (x ^^ t) b) = 2 := by
  cases x <;> cases b <;> simp [lightCount, Fintype.sum_bool]

lemma sum_sample_exchange {E J : Type} [Fintype E] [Fintype J] (f : J → Bool → Bool → E → ℝ) :
    (∑ j, ∑ t : Bool, ∑ z : Bool, ∑ e, f j t z e) =
      ∑ e, ∑ j, ∑ t : Bool, ∑ z : Bool, f j t z e := by
  calc
    (∑ j, ∑ t : Bool, ∑ z : Bool, ∑ e, f j t z e)
      = ∑ j, ∑ t : Bool, ∑ e, ∑ z : Bool, f j t z e := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => sum_comm
    _ = ∑ j, ∑ e, ∑ t : Bool, ∑ z : Bool, f j t z e := by
          refine sum_congr rfl fun j _ => sum_comm
    _ = ∑ e, ∑ j, ∑ t : Bool, ∑ z : Bool, f j t z e := sum_comm

/-- The mean cost for a single edge is at most its square price. -/
theorem Wiring.single_cost {V E J : Type} [Fintype J]
    (w : Wiring V E) (c : Label V E → ℝ) (hc : ∀ t, 0 ≤ c t)
    (h : V → Slot) (m : E → ℕ) (A : J → V → Bool) (r : J → E → Bool)
    (hf : ∀ v, 2 * (univ.filter fun j => A j v = true).card = Fintype.card J)
    (hp : ∀ j v, A j v = false → w.view v (r j) (h v + 1) = w.view v (r j) (h v + 2))
    (e : E) (he : m e = 1)
    (hi : ∀ b, (w.port (e,b)).2 ≠ h (w.port (e,b)).1) :
    (∑ j, ∑ t : Bool, ∑ z : Bool, w.squareCost c (w.sample h m (w.saving c) A r j t z) e) ≤
      (Fintype.card J : ℝ) * (4 * squarePrice (w.heavyPrice c e) (lightPrice c e) (m e)) := by
  let n : J → Bool → Bool → E → ℕ := fun j t z =>
    w.raised m (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c))
  have hsplit :
      (∑ j, ∑ t : Bool, ∑ z : Bool, w.squareCost c (w.sample h m (w.saving c) A r j t z) e) =
        (∑ b : Bool,
          (∑ j, ∑ t : Bool, ∑ z : Bool,
            (w.sample h m (w.saving c) A r j t z (.inr (.inl (w.port (e, b)))) : ℝ)) *
          c (.inr (.inl (w.port (e, b))))) +
        (∑ b : Bool,
          (∑ j, ∑ t : Bool, ∑ z : Bool,
            (w.sample h m (w.saving c) A r j t z (.inr (.inr (e, b))) : ℝ)) *
          c (.inr (.inr (e, b)))) := by
    simp only [Wiring.squareCost, sum_add_distrib]
    congr 1
    · rw [sum_sample_exchange]
      refine sum_congr rfl fun b _ => ?_
      simp only [sum_mul]
    · rw [sum_sample_exchange]
      refine sum_congr rfl fun b _ => ?_
      simp only [sum_mul]
  have hheavy :
      (∑ b : Bool,
        (∑ j, ∑ t : Bool, ∑ z : Bool,
          (w.sample h m (w.saving c) A r j t z (.inr (.inl (w.port (e, b)))) : ℝ)) *
        c (.inr (.inl (w.port (e, b))))) ≤
      (3 * (Fintype.card J : ℝ)) * w.heavyPrice c e := by
    rw [Wiring.heavyPrice, mul_sum]
    refine sum_le_sum fun b _ => ?_
    have hnat :
        (∑ j, ∑ t : Bool, ∑ z : Bool,
          w.sample h m (w.saving c) A r j t z (.inr (.inl (w.port (e, b))))) ≤
        3 * Fintype.card J :=
      w.heavy_average h (w.saving c) A r hf hp n (w.port (e, b)).1 (w.port (e, b)).2 (hi b)
    have hreal :
        (∑ j, ∑ t : Bool, ∑ z : Bool,
          (w.sample h m (w.saving c) A r j t z (.inr (.inl (w.port (e, b)))) : ℝ)) ≤
        3 * (Fintype.card J : ℝ) := by
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hreal (hc _)
  have hlight :
      (∑ b : Bool,
        (∑ j, ∑ t : Bool, ∑ z : Bool,
          (w.sample h m (w.saving c) A r j t z (.inr (.inr (e, b))) : ℝ)) *
        c (.inr (.inr (e, b)))) =
      (2 * (Fintype.card J : ℝ)) * lightPrice c e := by
    rw [lightPrice, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    have hcount (j : J) :
        (∑ t : Bool, ∑ z : Bool,
          (w.sample h m (w.saving c) A r j t z (.inr (.inr (e, b))) : ℝ)) = 2 := by
      have hnat :
          (∑ t : Bool, ∑ z : Bool,
            w.sample h m (w.saving c) A r j t z (.inr (.inr (e, b)))) = 2 := by
        have hraised (t z : Bool) :
            w.raised m (w.anchor h (A j) (fun f => r j f ^^ t) z (w.saving c)) e = 1 := by
          simp [Wiring.raised, he]
        simp only [Wiring.sample, Wiring.axisCount, hraised]
        exact light_pair_sum (r j e) b
      exact_mod_cast hnat
    simp_rw [hcount]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  calc
    (∑ j, ∑ t : Bool, ∑ z : Bool, w.squareCost c (w.sample h m (w.saving c) A r j t z) e)
      = (∑ b : Bool,
          (∑ j, ∑ t : Bool, ∑ z : Bool,
            (w.sample h m (w.saving c) A r j t z (.inr (.inl (w.port (e, b)))) : ℝ)) *
          c (.inr (.inl (w.port (e, b))))) +
        (∑ b : Bool,
          (∑ j, ∑ t : Bool, ∑ z : Bool,
            (w.sample h m (w.saving c) A r j t z (.inr (.inr (e, b))) : ℝ)) *
          c (.inr (.inr (e, b)))) := hsplit
    _ ≤ (3 * (Fintype.card J : ℝ)) * w.heavyPrice c e +
        (2 * (Fintype.card J : ℝ)) * lightPrice c e := by
          rw [hlight]
          exact add_le_add_right hheavy _
    _ = (Fintype.card J : ℝ) * (4 * squarePrice (w.heavyPrice c e) (lightPrice c e) (m e)) := by
          rw [he]
          simp only [squarePrice, ↓reduceIte]
          ring

#print axioms Wiring.single_cost

end Hexagon
