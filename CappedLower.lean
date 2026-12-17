import ThetaTour
import SelectedCutTours

/-!
# Capped three-rail tour bound

Each tour on three covered rails has a minimum cost of `4 * h + 2`
when each lane change adds one unit to the rail distance.
-/

namespace CappedRails

open TSPRealTours SelectedCutTours

private def laneChanges {V : Type*} (lane : V → Fin 3) (a : V) : List V → V → ℕ
  | [], z => if lane a = lane z then 0 else 1
  | b :: l, z => (if lane a = lane b then 0 else 1) + laneChanges lane b l z

private def inLane {V : Type*} (lane : V → Fin 3) (i : Fin 3) (v : V) : Bool :=
  decide (lane v = i)

private def loPart {V : Type*} (lane : V → Fin 3) (p : V → ℕ)
    (i : Fin 3) (x : ℕ) (v : V) : Bool :=
  decide (lane v = i ∧ p v ≤ x)

private def hiPart {V : Type*} (lane : V → Fin 3) (p : V → ℕ)
    (i : Fin 3) (x : ℕ) (v : V) : Bool :=
  decide (lane v = i ∧ x < p v)

private theorem pathCost_add {V : Type*} (f g : V → V → ℝ) (a : V) (l : List V) (z : V) :
    pathCost (fun u v => f u v + g u v) a l z = pathCost f a l z + pathCost g a l z := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
      simp only [pathCost, ih b]
      ring

private theorem pathCost_laneChanges {V : Type*} (lane : V → Fin 3)
    (a : V) (l : List V) (z : V) :
    pathCost (fun u v => if lane u = lane v then (0 : ℝ) else 1) a l z =
      (laneChanges lane a l z : ℝ) := by
  induction l generalizing a with
  | nil =>
      simp only [pathCost, laneChanges]
      split_ifs <;> simp
  | cons b l ih =>
      simp only [pathCost, laneChanges, ih b, Nat.cast_add]
      split_ifs <;> simp

private theorem arc_sum_inLane {V : Type*} (lane : V → Fin 3) (u v : V) :
    (∑ i : Fin 3, if inLane lane i u != inLane lane i v then (1 : ℕ) else 0) =
      2 * if lane u = lane v then 0 else 1 := by
  generalize hu : lane u = iu
  generalize hv : lane v = iv
  fin_cases iu <;> fin_cases iv <;> simp [Fin.sum_univ_three, inLane, hu, hv]

private theorem sum_crossing_inLane {V : Type*} (lane : V → Fin 3)
    (a : V) (l : List V) (z : V) :
    (∑ i : Fin 3, crossing (inLane lane i) a l z) = 2 * laneChanges lane a l z := by
  induction l generalizing a with
  | nil =>
      simpa [crossing, laneChanges] using arc_sum_inLane lane a z
  | cons b l ih =>
      simp only [crossing, laneChanges, Finset.sum_add_distrib, ih b]
      have harc := arc_sum_inLane lane a b
      omega

private theorem up_ge_one {V : Type*} (s : V → Bool) (a z : V) (l : List V)
    (ha : s a = false) (ht : ∃ b ∈ l, s b = true) : 1 ≤ up s a l z := by
  induction l generalizing a with
  | nil => simp at ht
  | cons b l ih =>
      cases hb : s b
      · obtain ⟨v, hv, hvt⟩ := ht
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [hb] at hvt
        · simpa [up, ha, hb] using ih b hb ⟨v, hv, hvt⟩
      · simp [up, ha, hb]

private theorem crossing_ge_two {V : Type*} (s : V → Bool) {a : V} {l : List V}
    (ht : IsTour a l) (hdiff : ∃ u v, s u ≠ s v) :
    2 ≤ crossing s a l a := by
  obtain ⟨u, v, huv⟩ := hdiff
  have hf : ∃ w, s w = false := by
    cases hsu : s u
    · exact ⟨u, hsu⟩
    · cases hsv : s v
      · exact ⟨v, hsv⟩
      · exact (huv (hsu.trans hsv.symm)).elim
  have htrue : ∃ w, s w = true := by
    cases hsu : s u
    · cases hsv : s v
      · exact (huv (hsu.trans hsv.symm)).elim
      · exact ⟨v, hsv⟩
    · exact ⟨u, hsu⟩
  cases ha : s a
  · obtain ⟨w, hw⟩ := htrue
    have hwa : w ≠ a := by
      intro h
      subst w
      simp [ha] at hw
    have hu := up_ge_one s a a l ha ⟨w, (ht.2.2 w).resolve_left hwa, hw⟩
    rw [closed_crossing]
    omega
  · rw [← crossing_compl s a a l]
    obtain ⟨w, hw⟩ := hf
    have hwa : w ≠ a := by
      intro h
      subst w
      simp [ha] at hw
    have hac : sᶜ a = false := by simp [Bool.compl_eq_bnot, ha]
    have hwc : sᶜ w = true := by simp [Bool.compl_eq_bnot, hw]
    have hu := up_ge_one sᶜ a a l hac ⟨w, (ht.2.2 w).resolve_left hwa, hwc⟩
    rw [closed_crossing]
    omega

private theorem crossing_inLane_ge_two {V : Type*} (h : ℕ) (lane : V → Fin 3) (p : V → ℕ)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, lane v = i ∧ p v = j)
    {a : V} {l : List V} (ht : IsTour a l) (i : Fin 3) :
    2 ≤ crossing (inLane lane i) a l a := by
  obtain ⟨u, hlu, _⟩ := hcover i 0 (Nat.zero_le h)
  have hne : i + 1 ≠ i := by
    fin_cases i <;> decide
  obtain ⟨v, hlv, _⟩ := hcover (i + 1) 0 (Nat.zero_le h)
  apply crossing_ge_two (inLane lane i) ht
  refine ⟨u, v, ?_⟩
  simp [inLane, hlu, hlv, hne]

private theorem arc_split_crossing_le {V : Type*} (h : ℕ) (lane : V → Fin 3) (p : V → ℕ)
    (i : Fin 3) (x : Fin h) (u v : V) :
    (if loPart lane p i x.val u != loPart lane p i x.val v then 1 else 0) +
      (if hiPart lane p i x.val u != hiPart lane p i x.val v then 1 else 0) ≤
    (if inLane lane i u != inLane lane i v then 1 else 0) +
      2 * ThetaTour.intervalUse h lane p i x u v := by
  unfold loPart hiPart inLane ThetaTour.intervalUse
  by_cases hui : lane u = i <;> by_cases hvi : lane v = i
  · have huv : lane u = lane v := hui.trans hvi.symm
    simp only [hui, hvi, dif_pos huv, ↓reduceIte, decide_true, true_and, bne_self_eq_false]
    by_cases hpu : p u ≤ x.val <;> by_cases hpv : p v ≤ x.val <;>
      simp [hpu, hpv, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  · have huv : lane u ≠ lane v := fun h => hvi (h.symm.trans hui)
    simp only [hui, hvi, dif_neg huv, decide_true, decide_false, true_and, false_and,
      Bool.bne_false, bne_self_eq_false]
    by_cases hpu : p u ≤ x.val <;> simp [hpu, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  · have huv : lane u ≠ lane v := fun h => hui (h.trans hvi)
    simp only [hui, hvi, dif_neg huv, decide_true, decide_false, true_and, false_and,
      Bool.false_bne, bne_self_eq_false]
    by_cases hpv : p v ≤ x.val <;> simp [hpv, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  · simp [hui, hvi]

private theorem crossing_split_le {V : Type*} (h : ℕ) (lane : V → Fin 3) (p : V → ℕ)
    (i : Fin 3) (x : Fin h) (a : V) (l : List V) (z : V) :
    crossing (loPart lane p i x.val) a l z + crossing (hiPart lane p i x.val) a l z ≤
      crossing (inLane lane i) a l z + 2 * ThetaTour.usage h lane p i x a l z := by
  induction l generalizing a with
  | nil =>
      exact arc_split_crossing_le h lane p i x a z
  | cons b l ih =>
      simp only [crossing, ThetaTour.usage]
      have harc := arc_split_crossing_le h lane p i x a b
      have htail := ih b
      omega

private theorem crossing_inLane_ge_four_of_usage_zero {V : Type*}
    (h : ℕ) (lane : V → Fin 3) (p : V → ℕ)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, lane v = i ∧ p v = j)
    {a : V} {l : List V} (ht : IsTour a l) (i : Fin 3) (x : Fin h)
    (hzero : ThetaTour.usage h lane p i x a l a = 0) :
    4 ≤ crossing (inLane lane i) a l a := by
  obtain ⟨u, hlu, hpu⟩ := hcover i 0 (Nat.zero_le h)
  obtain ⟨v, hlv, hpv⟩ := hcover i h (le_refl h)
  have hx := x.isLt
  have hlo : 2 ≤ crossing (loPart lane p i x.val) a l a := by
    apply crossing_ge_two (loPart lane p i x.val) ht
    refine ⟨u, v, ?_⟩
    simp [loPart, hlu, hpu, hlv, hpv, Nat.not_le_of_lt hx]
  have hhi : 2 ≤ crossing (hiPart lane p i x.val) a l a := by
    apply crossing_ge_two (hiPart lane p i x.val) ht
    refine ⟨u, v, ?_⟩
    simp [hiPart, hlu, hpu, hlv, hpv, hx]
  have hsplit := crossing_split_le h lane p i x a l a
  omega

/-- Each tour on three covered rails has a minimum cost of `4 * h + 2`. -/
theorem tour_lower {V : Type*} [Fintype V] [DecidableEq V]
    (h : ℕ) (lane : V → Fin 3) (p : V → ℕ)
    (hh : 3 ≤ h) (hp : ∀ u, p u ≤ h)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, lane v = i ∧ p v = j)
    {a : V} {l : List V} (ht : TSPRealTours.IsTour a l) :
    4 * (h : ℝ) + 2 ≤
      TSPRealTours.pathCost
        (fun u v => ThetaMetric.dist h lane p u v + if lane u = lane v then (0 : ℝ) else 1)
        a l a := by
  rw [pathCost_add, pathCost_laneChanges]
  have hsumK := sum_crossing_inLane lane a l a
  have hc2 (j : Fin 3) : 2 ≤ crossing (inLane lane j) a l a :=
    crossing_inLane_ge_two h lane p hcover ht j
  by_cases hzero : ∃ i : Fin 3, ∃ x : Fin h, ThetaTour.usage h lane p i x a l a = 0
  · obtain ⟨i, x, hx0⟩ := hzero
    have hc4 : 4 ≤ crossing (inLane lane i) a l a :=
      crossing_inLane_ge_four_of_usage_zero h lane p hcover ht i x hx0
    have hK4 : 4 ≤ laneChanges lane a l a := by
      have h0 := hc2 0
      have h1 := hc2 1
      have h2 := hc2 2
      rw [Fin.sum_univ_three] at hsumK
      fin_cases i <;> simp at hc4 <;> omega
    have hvert := ThetaTour.tour_lower h lane p hp (fun i j _ hj => hcover i j hj.le)
      (by omega : 2 ≤ h) ht
    have hvertR : 4 * (h : ℝ) - 2 ≤ pathCost (ThetaMetric.dist h lane p) a l a := by
      have hsub : ((4 * h - 2 : ℕ) : ℝ) = 4 * (h : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 4 * h)]
        push_cast
        rfl
      linarith
    have hKR : (4 : ℝ) ≤ (laneChanges lane a l a : ℝ) := by exact_mod_cast hK4
    linarith
  · push_neg at hzero
    have hK3 : 3 ≤ laneChanges lane a l a := by
      have h0 := hc2 0
      have h1 := hc2 1
      have h2 := hc2 2
      rw [Fin.sum_univ_three] at hsumK
      omega
    have hheight (x : Fin h) : 4 ≤ ∑ i : Fin 3, ThetaTour.usage h lane p i x a l a := by
      have hge3 : 3 ≤ ∑ i : Fin 3, ThetaTour.usage h lane p i x a l a := by
        have h0 : 1 ≤ ThetaTour.usage h lane p 0 x a l a := Nat.pos_of_ne_zero (hzero 0 x)
        have h1 : 1 ≤ ThetaTour.usage h lane p 1 x a l a := Nat.pos_of_ne_zero (hzero 1 x)
        have h2 : 1 ≤ ThetaTour.usage h lane p 2 x a l a := Nat.pos_of_ne_zero (hzero 2 x)
        rw [Fin.sum_univ_three]
        omega
      rcases ThetaTour.height_even h lane p hp (r := a) (l := l) x with ⟨q, hq⟩
      omega
    have hsumNat : 4 * h ≤ ∑ i : Fin 3, ∑ x : Fin h, ThetaTour.usage h lane p i x a l a := by
      rw [Finset.sum_comm]
      calc
        4 * h = ∑ _x : Fin h, 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ x : Fin h, ∑ i : Fin 3, ThetaTour.usage h lane p i x a l a :=
          Finset.sum_le_sum fun x _ => hheight x
    have hvertR : 4 * (h : ℝ) ≤ pathCost (ThetaMetric.dist h lane p) a l a := by
      rw [ThetaTour.pathCost_eq_usage h lane p hp a l a]
      exact_mod_cast hsumNat
    have hKR : (3 : ℝ) ≤ (laneChanges lane a l a : ℝ) := by exact_mod_cast hK3
    linarith

#print axioms tour_lower

end CappedRails
