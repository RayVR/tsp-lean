import HexagonSinglePrice
import HexagonMatchedPrice
import HexagonActive

/-!
# Average square cost

The mean cost of a square is at most its price.
For each edge in the matching the mean equals the price.
-/

namespace Hexagon

open Finset

/-- The sum of the prices bounds the mean total cost of the squares. -/
theorem Wiring.square_average {V E J : Type} [Fintype E] [Fintype J]
    (w : Wiring V E) (c : Label V E → ℝ) (hc : ∀ t, 0 ≤ c t)
    (P : Finset E) (h : V → Slot) (hp : ∀ v i, w.edge v i ∈ P ↔ i = h v)
    (m : E → ℕ) (hm : ∀ e, m e ≤ 2) (hs : ∀ e, m e = 1 ↔ e ∉ P)
    (A : J → V → Bool) (r : J → E → Bool)
    (hd : ∀ j e, e ∈ P → A j (w.ends e).1 ≠ A j (w.ends e).2)
    (hf : ∀ v, 2 * (univ.filter fun j => A j v = true).card = Fintype.card J)
    (ha : ∀ j v, A j v = false → w.view v (r j) (h v + 1) = w.view v (r j) (h v + 2)) :
    (∑ j, ∑ t : Bool, ∑ z : Bool, ∑ e, w.squareCost c (w.sample h m (w.saving c) A r j t z) e) ≤
      (Fintype.card J : ℝ) * (4 * ∑ e, squarePrice (w.heavyPrice c e) (lightPrice c e) (m e)) := by
  rw [sum_sample_exchange, mul_sum, mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases heP : e ∈ P
  · have hm02 : m e = 0 ∨ m e = 2 := by
      have hmle := hm e
      have hne1 : m e ≠ 1 := fun h1 => (hs e).mp h1 heP
      omega
    have hport : ∀ b, (w.port (e, b)).2 = h (w.port (e, b)).1 := fun b =>
      (hp (w.port (e, b)).1 (w.port (e, b)).2).mp (by rw [w.port_edge]; exact heP)
    have hmatched :
        (∑ j, ∑ t : Bool, ∑ z : Bool, w.squareCost c (w.sample h m (w.saving c) A r j t z) e) =
          (Fintype.card J : ℝ) * (4 * squarePrice (w.heavyPrice c e) (lightPrice c e) (m e)) := by
      have hterm : ∀ j,
          (∑ t : Bool, ∑ z : Bool, w.squareCost c (w.sample h m (w.saving c) A r j t z) e) =
            4 * squarePrice (w.heavyPrice c e) (lightPrice c e) (m e) := fun j =>
        w.matched_cost c h m A r j e hm02 hport (hd j e heP)
      simp_rw [hterm]
      rw [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq hmatched
  · have hm1 : m e = 1 := (hs e).mpr heP
    have hport : ∀ b, (w.port (e, b)).2 ≠ h (w.port (e, b)).1 := fun b hb => by
      have hmem : w.edge (w.port (e, b)).1 (w.port (e, b)).2 ∈ P :=
        (hp (w.port (e, b)).1 (w.port (e, b)).2).mpr hb
      rw [w.port_edge] at hmem
      exact heP hmem
    exact w.single_cost c hc h m A r hf ha e hm1 hport

#print axioms Wiring.square_average

end Hexagon

/-!
# Price split for an axis count

Each unit count is not more than two at the slot after the matching slot.
At the other slots, each unit count is not more than one.
The sum of the heavy and light costs is equal to the sum of the square costs.
-/

namespace Hexagon

open Finset

theorem Wiring.price_split {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (w : Wiring V E) (c : Label V E → ℝ) (hc : ∀ z, 0 ≤ c z)
    (P : Finset E) (h : V → Slot) (hp : ∀ v i, w.edge v i ∈ P ↔ i = h v)
    (n : E → ℕ) (a : V → Bool) (s : E → Bool) (z : Bool) :
    let N := w.axisCount h n a s z
    (∑ u, (N u : ℝ) * c u) ≤
      (∑ t, c (.inl t)) + (∑ e ∈ P, w.unitExtra c e) + ∑ e, w.squareCost c N e := by
  intro N
  have hsplit : (∑ u, (N u : ℝ) * c u) =
      (∑ t, (N (.inl t) : ℝ) * c (.inl t)) +
      ((∑ t, (N (.inr (.inl t)) : ℝ) * c (.inr (.inl t))) +
        ∑ p, (N (.inr (.inr p)) : ℝ) * c (.inr (.inr p))) := by
    simp only [Fintype.sum_sum_type]
  have hsq :
      (∑ t, (N (.inr (.inl t)) : ℝ) * c (.inr (.inl t))) +
        (∑ p, (N (.inr (.inr p)) : ℝ) * c (.inr (.inr p))) =
      ∑ e, w.squareCost c N e := by
    simp only [Wiring.squareCost, sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      exact w.slot_sum fun v i => (N (.inr (.inl (v, i))) : ℝ) * c (.inr (.inl (v, i)))
    · rw [Fintype.sum_prod_type]
  have hextra :
      (∑ v, ∑ i : Slot, if i = h v + 1 then c (.inl (v, i)) else 0) =
      ∑ e ∈ P, w.unitExtra c e := by
    calc
      (∑ v, ∑ i : Slot, if i = h v + 1 then c (.inl (v, i)) else 0)
          = ∑ v, ∑ i : Slot, if w.edge v i ∈ P then c (.inl (v, i + 1)) else 0 := by
              refine sum_congr rfl fun v _ => ?_
              rw [← Equiv.sum_comp (Equiv.addRight (1 : Slot))]
              refine sum_congr rfl fun i _ => ?_
              simp only [Equiv.coe_addRight, add_right_cancel_iff, hp v i]
      _ = ∑ e, ∑ b, if w.edge (w.port (e, b)).1 (w.port (e, b)).2 ∈ P
            then c (.inl ((w.port (e, b)).1, (w.port (e, b)).2 + 1)) else 0 :=
            w.slot_sum fun v i => if w.edge v i ∈ P then c (.inl (v, i + 1)) else 0
      _ = ∑ e, if e ∈ P then w.unitExtra c e else 0 := by
            refine sum_congr rfl fun e _ => ?_
            simp only [w.port_edge, Wiring.unitExtra]
            split_ifs <;> simp
      _ = ∑ e ∈ P, w.unitExtra c e := by
            rw [sum_ite_mem, univ_inter]
  have hunit :
      (∑ t, (N (.inl t) : ℝ) * c (.inl t)) ≤
      (∑ t, c (.inl t)) + ∑ e ∈ P, w.unitExtra c e := by
    rw [← hextra, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hle : N (.inl (v, i)) ≤ if i = h v + 1 then 2 else 1 := by
      simpa only [N, Wiring.axisCount] using
        unit_le (h v) i (w.view v s (h v + 1)) (w.view v s (h v + 2)) (a v)
    have hleR : (N (.inl (v, i)) : ℝ) ≤ if i = h v + 1 then 2 else 1 := by
      exact_mod_cast hle
    calc
      (N (.inl (v, i)) : ℝ) * c (.inl (v, i))
          ≤ (if i = h v + 1 then (2 : ℝ) else 1) * c (.inl (v, i)) :=
            mul_le_mul_of_nonneg_right hleR (hc (.inl (v, i)))
      _ = c (.inl (v, i)) + if i = h v + 1 then c (.inl (v, i)) else 0 := by
            split_ifs <;> ring
  rw [hsplit, hsq]
  exact add_le_add_right hunit _

#print axioms Wiring.price_split

end Hexagon

/-!
# Cheap axis choice

One index and one pair of bits give a square cost at most the sum of the prices.
The estimate also includes the unit edges.
-/

namespace Hexagon

open Finset RailBridge

/-- One choice satisfies the anchor condition and the cost bound. -/
theorem Wiring.cheap_axis {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (c : Label V E → ℝ) (hd : ∀ t, 0 ≤ c t)
    (P : Finset E) (h : V → Slot) (hp : ∀ v i, w.edge v i ∈ P ↔ i = h v)
    (m : E → ℕ) (hm : ∀ e, m e ≤ 2) (hs : ∀ e, m e = 1 ↔ e ∉ P) :
    ∃ (a : V → Bool) (s : E → Bool) (z : Bool),
      (∀ v, a v = true → choice (w.view v s (h v + 1)) (w.view v s (h v + 2)) z = true) ∧
      (∑ u, (w.axisCount h (w.raised m a) a s z u : ℝ) * c u) ≤ w.estimate c P m := by
  obtain ⟨J, _, _, A, r, hdiff, hhalf, hsame⟩ := w.active_law hc P h hp
  have havg := w.square_average c hd P h hp m hm hs A r hdiff hhalf hsame
  let budget : ℝ := ∑ e, squarePrice (w.heavyPrice c e) (lightPrice c e) (m e)
  have hex : ∃ (j : J) (t z : Bool),
      (∑ e, w.squareCost c (w.sample h m (w.saving c) A r j t z) e) ≤ budget := by
    by_contra hgt
    push_neg at hgt
    have hlt :
        (∑ _j : J, ∑ _t : Bool, ∑ _z : Bool, budget) <
          ∑ j : J, ∑ t : Bool, ∑ z : Bool,
            ∑ e, w.squareCost c (w.sample h m (w.saving c) A r j t z) e := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_
      refine sum_lt_sum_of_nonempty univ_nonempty fun t _ => ?_
      exact sum_lt_sum_of_nonempty univ_nonempty fun z _ => hgt j t z
    have hconst : (∑ _j : J, ∑ _t : Bool, ∑ _z : Bool, budget) =
        (Fintype.card J : ℝ) * (4 * budget) := by
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hconst] at hlt
    exact not_lt_of_ge havg hlt
  obtain ⟨j, t, z, hsq⟩ := hex
  let s : E → Bool := fun e => r j e ^^ t
  let a : V → Bool := w.anchor h (A j) s z (w.saving c)
  refine ⟨a, s, z, ?_, ?_⟩
  · intro v hav
    simp only [a, Wiring.anchor, Bool.and_eq_true] at hav
    exact hav.2
  · have hsplit := w.price_split c hd P h hp (w.raised m a) a s z
    exact le_trans hsplit (add_le_add_left hsq _)

#print axioms Wiring.cheap_axis

end Hexagon
