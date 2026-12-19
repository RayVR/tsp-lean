import HexagonPrices
import CubicSlots
import CubicCharges

/-!
# Choice of a matching for the estimate

Select one matching from a list in which each edge occurs in one third of the matchings.
Repair this matching to get a walk with the 4/3 bound on the estimate.
-/

namespace Hexagon

open Finset RailBridge

private theorem squarePrice_le (H L : ℝ) {n : ℕ} (hn : n ≤ 2) (hne : n ≠ 1) :
    squarePrice H L n ≤ H + min (L - H) 0 / 2 + (n : ℝ) * max (L - H) 0 / 2 := by
  have h02 : n = 0 ∨ n = 2 := by omega
  rcases h02 with rfl | rfl
  · simp [squarePrice]
  · simp only [squarePrice, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
    rcases le_total (L - H) 0 with hD | hD
    · rw [min_eq_left hD, max_eq_right hD]
      linarith
    · rw [min_eq_right hD, max_eq_left hD]
      linarith

private theorem avg_price_le {k : ℕ} (hk : 4 ≤ k) {H L a : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (ha : ((k : ℝ) + 2) / (4 * k) ≤ a) (hu : a ≤ 1 / 2) :
    (2 * (3 / 4 * H + 1 / 2 * L) +
      (H + min (L - H) 0 / 2 + 2 / (k : ℝ) * max (L - H) 0)) / 3 ≤
      4 / 3 * ((1 - a) * H + a * L) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases le_total H L with hHL | hLH
  · have hD : 0 ≤ L - H := sub_nonneg.mpr hHL
    rw [min_eq_right hD, max_eq_left hD]
    have ha4 : 1 + 2 / (k : ℝ) ≤ 4 * a := by
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      have hEq : 4 * (((k : ℝ) + 2) / (4 * (k : ℝ))) = 1 + 2 / (k : ℝ) := by
        field_simp
        ring
      linarith
    have hprod : (1 + 2 / (k : ℝ)) * (L - H) ≤ (4 * a) * (L - H) :=
      mul_le_mul_of_nonneg_right ha4 hD
    linarith
  · have hD : L - H ≤ 0 := sub_nonpos.mpr hLH
    rw [min_eq_left hD, max_eq_right hD]
    have hprod : (4 * a) * (H - L) ≤ 2 * (H - L) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hLH)
    linarith

theorem Wiring.choose_estimate {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (hk : 4 ≤ k) (c : Label V E → ℝ) (hd : ∀ t, 0 ≤ c t)
    (a : E → ℝ) (ha : ∀ e, ((k : ℝ) + 2) / (4 * k) ≤ a e) (hu : ∀ e, a e ≤ 1 / 2)
    (hb : w.charges k) :
    ∃ (P : Finset E) (m : E → ℕ), Walk w m ∧ (∀ e, m e = 1 ↔ e ∉ P) ∧
      (∀ v, ∃! i, w.edge v i ∈ P) ∧ w.estimate c P m ≤
        4 / 3 * ((∑ t, c (.inl t)) + ∑ e, ((1 - a e) * w.heavyPrice c e + a e * lightPrice c e)) := by
  let U : E → ℝ := w.unitExtra c
  let H : E → ℝ := w.heavyPrice c
  let L : E → ℝ := lightPrice c
  let D : E → ℝ := fun e => L e - H e
  let p : E → ℝ := fun e => max (D e) 0
  let Q : E → ℝ := fun e => 3 / 4 * H e + 1 / 2 * L e
  let R : E → ℝ := fun e => H e + min (D e) 0 / 2 + (2 / (k : ℝ)) * p e
  have hunit_sum : (∑ e, U e) = ∑ t, c (.inl t) := by
    have hslot := w.slot_sum (fun v i => c (.inl (v, i + 1)))
    have hshift : ∀ v : V, (∑ i : Slot, c (.inl (v, i + 1))) = ∑ i : Slot, c (.inl (v, i)) :=
      fun v => Equiv.sum_comp (Equiv.addRight (1 : Slot)) (fun i => c (.inl (v, i)))
    calc
      (∑ e, U e) = ∑ v, ∑ i : Slot, c (.inl (v, i + 1)) := hslot.symm
      _ = ∑ v, ∑ i : Slot, c (.inl (v, i)) := sum_congr rfl fun v _ => hshift v
      _ = ∑ t, c (.inl t) := (Fintype.sum_prod_type (fun t : V × Slot => c (.inl t))).symm
  obtain ⟨J, _, _, F, hcov, hfreq⟩ := matching_law w hc
  obtain ⟨j, hj⟩ := expensive_matching F hfreq (fun e => Q e - R e - U e)
  let P : Finset E := F j
  have hp : ∀ e, 0 ≤ p e := fun e => le_max_right (D e) 0
  obtain ⟨m, hm, hm1, hrep⟩ := w.repair_matching hc hk hb F hcov hfreq j p hp
  have hmp_split :
      (∑ e, (m e : ℝ) * p e) = (∑ e ∈ P, (m e : ℝ) * p e) + ((∑ e, p e) - ∑ e ∈ P, p e) := by
    have h1 := (sum_add_sum_compl P (fun e => (m e : ℝ) * p e)).symm
    have h2 := (sum_add_sum_compl P p).symm
    have h3 : (∑ e ∈ Pᶜ, (m e : ℝ) * p e) = ∑ e ∈ Pᶜ, p e := by
      refine sum_congr rfl fun e he => ?_
      have hme : m e = 1 := (hm1 e).mpr (mem_compl.mp he)
      simp [hme]
    linarith only [h1, h2, h3]
  have hmpP : (∑ e ∈ P, (m e : ℝ) * p e) / 2 ≤ ∑ e ∈ P, (2 / (k : ℝ)) * p e := by
    rw [← mul_sum]
    linarith only [hrep, hmp_split]
  have hsq_sum : (∑ e, squarePrice (H e) (L e) (m e)) ≤
      (∑ e, Q e) + ∑ e ∈ P, (R e - Q e) := by
    have hstep1 : (∑ e, squarePrice (H e) (L e) (m e)) ≤
        (∑ e ∈ P, (H e + min (D e) 0 / 2 + (m e : ℝ) * p e / 2)) + ∑ e ∈ Pᶜ, Q e := by
      rw [← sum_add_sum_compl P (fun e => squarePrice (H e) (L e) (m e))]
      refine add_le_add ?_ ?_
      · refine sum_le_sum fun e he => ?_
        have hne1 : m e ≠ 1 := fun h1 => ((hm1 e).mp h1) he
        exact squarePrice_le (H e) (L e) (hm.bound e) hne1
      · refine sum_le_sum fun e he => ?_
        have h1 : m e = 1 := (hm1 e).mpr (mem_compl.mp he)
        simp [squarePrice, h1, Q]
    have hP_split : (∑ e ∈ P, (H e + min (D e) 0 / 2 + (m e : ℝ) * p e / 2)) =
        (∑ e ∈ P, (H e + min (D e) 0 / 2)) + (∑ e ∈ P, (m e : ℝ) * p e) / 2 := by
      rw [sum_add_distrib, ← sum_div]
    have hR_split : (∑ e ∈ P, R e) =
        (∑ e ∈ P, (H e + min (D e) 0 / 2)) + ∑ e ∈ P, (2 / (k : ℝ)) * p e := by
      simp only [R, sum_add_distrib]
    have hQ_split : (∑ e, Q e) = (∑ e ∈ P, Q e) + ∑ e ∈ Pᶜ, Q e :=
      (sum_add_sum_compl P Q).symm
    have hRQ_sub : (∑ e ∈ P, (R e - Q e)) = (∑ e ∈ P, R e) - ∑ e ∈ P, Q e :=
      sum_sub_distrib
    linarith only [hstep1, hP_split, hR_split, hQ_split, hRQ_sub, hmpP]
  have hest1 : w.estimate c P m ≤
      (∑ t, c (.inl t)) + (∑ e, Q e) + ∑ e ∈ P, (U e + R e - Q e) := by
    have hdef : w.estimate c P m =
        (∑ t, c (.inl t)) + (∑ e ∈ P, U e) + ∑ e, squarePrice (H e) (L e) (m e) := rfl
    have hsplit : (∑ e ∈ P, (U e + R e - Q e)) =
        (∑ e ∈ P, U e) + ∑ e ∈ P, (R e - Q e) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ => by ring
    linarith only [hdef, hsq_sum, hsplit]
  have hchoose : 3 * ∑ e ∈ P, (U e + R e - Q e) ≤ ∑ e, (U e + R e - Q e) := by
    have hneg1 : (∑ e, (Q e - R e - U e)) = - ∑ e, (U e + R e - Q e) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => by ring
    have hneg2 : (∑ e ∈ P, (Q e - R e - U e)) = - ∑ e ∈ P, (U e + R e - Q e) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => by ring
    linarith only [hj, hneg1, hneg2]
  have hest2 : w.estimate c P m ≤
      4 / 3 * (∑ t, c (.inl t)) + ∑ e, (2 * Q e + R e) / 3 := by
    have havg : (∑ e, Q e) + (∑ e, (U e + R e - Q e)) / 3 =
        (∑ e, U e) / 3 + ∑ e, (2 * Q e + R e) / 3 := by
      rw [sum_div, sum_div, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => by ring
    linarith only [hest1, hchoose, havg, hunit_sum]
  refine ⟨P, m, hm, hm1, hcov j, ?_⟩
  calc
    w.estimate c P m
        ≤ 4 / 3 * (∑ t, c (.inl t)) + ∑ e, (2 * Q e + R e) / 3 := hest2
    _ ≤ 4 / 3 * (∑ t, c (.inl t)) + ∑ e, 4 / 3 * ((1 - a e) * H e + a e * L e) := by
          refine add_le_add_left (sum_le_sum fun e _ => ?_) _
          exact avg_price_le hk (sum_nonneg fun _ _ => hd _) (sum_nonneg fun _ _ => hd _)
            (ha e) (hu e)
    _ = 4 / 3 * ((∑ t, c (.inl t)) +
          ∑ e, ((1 - a e) * w.heavyPrice c e + a e * lightPrice c e)) := by
          rw [← mul_sum, ← mul_add]

#print axioms Wiring.choose_estimate

end Hexagon
