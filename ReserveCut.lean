import ReserveWeight

/-!
# The odd cut bound for the reserve vertices

A cut between the two reserve vertices costs two or more.
In all other odd cuts, an odd number of rails cross.
One rail alone forces a split at a site. This split supplies the other four thirds.
-/

namespace RailBridge

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private lemma split_site_ge_four_thirds {d a : ℝ}
    (hd : 3 ≤ d) (ha1 : 1 ≤ a) (had : a ≤ d - 1) :
    (4 / 3 : ℝ) ≤
      a * (d - a) * (4 * (d - 3) / (3 * d * (d - 1))) + 2 * a * (2 / d) := by
  have hd0 : d ≠ 0 := by linarith
  have hd1 : d - 1 ≠ 0 := by linarith
  have hden : 0 < 3 * d * (d - 1) := by nlinarith
  have hid :
      a * (d - a) * (4 * (d - 3) / (3 * d * (d - 1))) + 2 * a * (2 / d) - 4 / 3 =
        4 * (a - 1) * (2 * d + (d - 3) * (d - a)) / (3 * d * (d - 1)) := by
    field_simp
    ring
  have hnum : 0 ≤ 4 * (a - 1) * (2 * d + (d - 3) * (d - a)) := by
    have h1 : 0 ≤ a - 1 := by linarith
    have h2 : 0 ≤ (d - 3) * (d - a) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiff : 0 ≤ 4 * (a - 1) * (2 * d + (d - 3) * (d - a)) / (3 * d * (d - 1)) :=
    div_nonneg hnum hden.le
  linarith

/-- The matrix satisfies the degree and odd cut conditions.
Each site has degree three or more, and the site graph is loopless and bridgeless. -/
theorem reservePoint_point
    (site : I × Bool → V)
    (hdeg : ∀ v, 3 ≤ reserveDegree site v)
    (hloop : ∀ i, site (i, false) ≠ site (i, true))
    (hbridge : ∀ g : V → Bool,
      (univ.filter fun i => g (site (i, false)) ≠ g (site (i, true))).card ≠ 1) :
    OddMatching.Point (reservePoint site) := by
  refine ⟨reservePoint_symm site, reservePoint_diag site, reservePoint_nonneg site hdeg,
    reservePoint_row site hdeg hloop, ?_⟩
  intro S hS
  rw [cutWeight_reservePoint site hloop S]
  let R : Finset I :=
    univ.filter fun i : I =>
      decide (Sum.inl (i, false) ∈ S) ≠ decide (Sum.inl (i, true) ∈ S)
  let aNat : V → ℕ := fun v =>
    (univ.filter fun p : I × Bool => site p = v ∧ Sum.inl p ∈ S).card
  let bNat : V → ℕ := fun v =>
    (univ.filter fun t : Bool => Sum.inr (v, t) ∈ S).card
  let siteCut : V → ℝ := fun v =>
    let a : ℝ := (aNat v : ℝ)
    let b : ℝ := (bNat v : ℝ)
    let d : ℝ := (reserveDegree site v : ℝ)
    a * (d - a) * (4 * (d - 3) / (3 * d * (d - 1))) +
      (2 - b) * a * (2 / d) + b * (d - a) * (2 / d)
  change 2 ≤ (2 / 3 : ℝ) * (R.card : ℝ) + ∑ v : V, siteCut v
  have ha_le (v : V) : aNat v ≤ reserveDegree site v := by
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hp).2.1⟩
  have hb_le (v : V) : bNat v ≤ 2 := by
    calc
      bNat v ≤ (univ : Finset Bool).card := card_le_card (filter_subset _ _)
      _ = 2 := by decide
  have hsite_nonneg (v : V) : 0 ≤ siteCut v := by
    dsimp only [siteCut]
    have hd3 : (3 : ℝ) ≤ (reserveDegree site v : ℝ) := by exact_mod_cast hdeg v
    have ha0 : (0 : ℝ) ≤ (aNat v : ℝ) := Nat.cast_nonneg _
    have had : (0 : ℝ) ≤ (reserveDegree site v : ℝ) - (aNat v : ℝ) := by
      have : (aNat v : ℝ) ≤ (reserveDegree site v : ℝ) := by exact_mod_cast ha_le v
      linarith
    have hb0 : (0 : ℝ) ≤ (bNat v : ℝ) := Nat.cast_nonneg _
    have hb2 : (0 : ℝ) ≤ 2 - (bNat v : ℝ) := by
      have : (bNat v : ℝ) ≤ 2 := by exact_mod_cast hb_le v
      linarith
    have halpha :
        0 ≤ 4 * ((reserveDegree site v : ℝ) - 3) /
          (3 * (reserveDegree site v : ℝ) * ((reserveDegree site v : ℝ) - 1)) := by
      exact div_nonneg (by linarith) (by nlinarith)
    have h1 :
        0 ≤ (aNat v : ℝ) * ((reserveDegree site v : ℝ) - (aNat v : ℝ)) *
          (4 * ((reserveDegree site v : ℝ) - 3) /
            (3 * (reserveDegree site v : ℝ) * ((reserveDegree site v : ℝ) - 1))) :=
      mul_nonneg (mul_nonneg ha0 had) halpha
    have h2 : 0 ≤ (2 - (bNat v : ℝ)) * (aNat v : ℝ) * (2 / (reserveDegree site v : ℝ)) :=
      mul_nonneg (mul_nonneg hb2 ha0) (by positivity)
    have h3 :
        0 ≤ (bNat v : ℝ) * ((reserveDegree site v : ℝ) - (aNat v : ℝ)) *
          (2 / (reserveDegree site v : ℝ)) :=
      mul_nonneg (mul_nonneg hb0 had) (by positivity)
    linarith
  have hrail_nonneg : 0 ≤ (2 / 3 : ℝ) * (R.card : ℝ) := by positivity
  by_cases hodd_b : ∃ v : V, bNat v = 1
  · obtain ⟨v₀, hv₀⟩ := hodd_b
    have hv₀_ge : 2 ≤ siteCut v₀ := by
      dsimp only [siteCut]
      rw [hv₀]
      have hd3 : (3 : ℝ) ≤ (reserveDegree site v₀ : ℝ) := by exact_mod_cast hdeg v₀
      have hd0 : (reserveDegree site v₀ : ℝ) ≠ 0 := by linarith
      have ha0 : (0 : ℝ) ≤ (aNat v₀ : ℝ) := Nat.cast_nonneg _
      have had : (0 : ℝ) ≤ (reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ) := by
        have : (aNat v₀ : ℝ) ≤ (reserveDegree site v₀ : ℝ) := by exact_mod_cast ha_le v₀
        linarith
      have halpha :
          0 ≤ 4 * ((reserveDegree site v₀ : ℝ) - 3) /
            (3 * (reserveDegree site v₀ : ℝ) * ((reserveDegree site v₀ : ℝ) - 1)) :=
        div_nonneg (by linarith) (by nlinarith)
      have hport_nn :
          0 ≤ (aNat v₀ : ℝ) * ((reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ)) *
            (4 * ((reserveDegree site v₀ : ℝ) - 3) /
              (3 * (reserveDegree site v₀ : ℝ) * ((reserveDegree site v₀ : ℝ) - 1))) :=
        mul_nonneg (mul_nonneg ha0 had) halpha
      have hdummy :
          (2 - ((1 : ℕ) : ℝ)) * (aNat v₀ : ℝ) * (2 / (reserveDegree site v₀ : ℝ)) +
            ((1 : ℕ) : ℝ) * ((reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ)) *
              (2 / (reserveDegree site v₀ : ℝ)) = 2 := by
        push_cast
        field_simp
        ring
      linarith
    have hsum_ge : siteCut v₀ ≤ ∑ v : V, siteCut v :=
      single_le_sum (fun v _ => hsite_nonneg v) (mem_univ v₀)
    linarith
  · push_neg at hodd_b
    have hb_even (v : V) : Even (bNat v) := by
      have hle := hb_le v
      have hne := hodd_b v
      rcases (show bNat v = 0 ∨ bNat v = 2 by omega) with h0 | h2
      · rw [h0]; exact Even.zero
      · rw [h2]; exact ⟨1, by omega⟩
    let PS : Finset (I × Bool) := univ.filter fun p : I × Bool => Sum.inl p ∈ S
    let DS : Finset (V × Bool) := univ.filter fun d : V × Bool => Sum.inr d ∈ S
    have hcard_split : S.card = PS.card + DS.card := by
      have hSsum : S.card = ∑ u : (I × Bool) ⊕ (V × Bool), if u ∈ S then 1 else 0 := by
        rw [← sum_filter]
        have : univ.filter (fun u => u ∈ S) = S := by ext u; simp
        rw [this]
        simp
      rw [hSsum, Fintype.sum_sum_type]
      simp [PS, DS]
    have hDS_card : DS.card = ∑ v : V, bNat v := by
      have h1 : DS.card = ∑ d : V × Bool, if Sum.inr d ∈ S then 1 else 0 := by
        simp [DS]
      rw [h1, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      simp [bNat]
    have hDS_even : Even DS.card := by
      rw [hDS_card]
      exact Finset.even_sum _ fun v _ => hb_even v
    have hPS_odd : Odd PS.card := by
      rcases hS with ⟨k, hk⟩
      rcases hDS_even with ⟨m, hm⟩
      refine ⟨k - m, ?_⟩
      omega
    have hR_odd : Odd R.card := by
      have hReq : R = univ.filter fun i : I =>
          decide ((i, false) ∈ PS) ≠ decide ((i, true) ∈ PS) := by
        ext i
        simp [R, PS]
      rw [hReq]
      exact odd_splitRails PS hPS_odd
    by_cases hR3 : 3 ≤ R.card
    · have hR3R : (3 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR3
      have hsum_nn : 0 ≤ ∑ v : V, siteCut v := sum_nonneg fun v _ => hsite_nonneg v
      linarith
    · have hR1 : R.card = 1 := by
        rcases hR_odd with ⟨k, hk⟩
        omega
      have hsplit_exists : ∃ v : V, 1 ≤ aNat v ∧ aNat v + 1 ≤ reserveDegree site v := by
        apply Classical.byContradiction
        intro hnosplit
        push_neg at hnosplit
        let g : V → Bool := fun v => decide (0 < aNat v)
        have hg (p : I × Bool) : g (site p) = decide (Sum.inl p ∈ S) := by
          by_cases hp : Sum.inl p ∈ S
          · have hpos : 0 < aNat (site p) :=
              card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, rfl, hp⟩⟩
            simp [g, hp, hpos]
          · have hlt : aNat (site p) < reserveDegree site (site p) := by
              apply card_lt_card
              rw [ssubset_iff_subset_ne]
              refine ⟨fun q hq => mem_filter.mpr ⟨mem_univ q, (mem_filter.mp hq).2.1⟩, ?_⟩
              intro heq
              have hp_mem : p ∈ univ.filter fun q : I × Bool =>
                  site q = site p ∧ Sum.inl q ∈ S := by
                rw [heq]
                exact mem_filter.mpr ⟨mem_univ p, rfl⟩
              exact hp (mem_filter.mp hp_mem).2.2
            have ha0 : aNat (site p) = 0 := by
              by_contra hne
              have h1 : 1 ≤ aNat (site p) := Nat.pos_of_ne_zero hne
              have := hnosplit (site p) h1
              omega
            simp [g, hp, ha0]
        have hfilt_eq :
            (univ.filter fun i : I => g (site (i, false)) ≠ g (site (i, true))) = R := by
          ext i
          simp [R, hg]
        have hbad : (univ.filter fun i : I => g (site (i, false)) ≠ g (site (i, true))).card = 1 := by
          rw [hfilt_eq, hR1]
        exact hbridge g hbad
      obtain ⟨v₀, hv₀_low, hv₀_high⟩ := hsplit_exists
      have hv₀_ge : (4 / 3 : ℝ) ≤ siteCut v₀ := by
        have hd3 : (3 : ℝ) ≤ (reserveDegree site v₀ : ℝ) := by exact_mod_cast hdeg v₀
        have ha1 : (1 : ℝ) ≤ (aNat v₀ : ℝ) := by exact_mod_cast hv₀_low
        have had : (aNat v₀ : ℝ) ≤ (reserveDegree site v₀ : ℝ) - 1 := by
          have : (aNat v₀ : ℝ) + 1 ≤ (reserveDegree site v₀ : ℝ) := by exact_mod_cast hv₀_high
          linarith
        have hcases : bNat v₀ = 0 ∨ bNat v₀ = 2 := by
          have := hb_le v₀
          have := hodd_b v₀
          omega
        rcases hcases with hb0 | hb2
        · have hstep := split_site_ge_four_thirds hd3 ha1 had
          dsimp only [siteCut]
          rw [hb0]
          push_cast
          linarith
        · have ha1' : (1 : ℝ) ≤ (reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ) := by linarith
          have had' :
              (reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ) ≤ (reserveDegree site v₀ : ℝ) - 1 := by
            linarith
          have hstep := split_site_ge_four_thirds hd3 ha1' had'
          have hrew :
              ((reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ)) *
                ((reserveDegree site v₀ : ℝ) - ((reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ))) =
              (aNat v₀ : ℝ) * ((reserveDegree site v₀ : ℝ) - (aNat v₀ : ℝ)) := by
            ring
          rw [hrew] at hstep
          dsimp only [siteCut]
          rw [hb2]
          push_cast
          linarith
      have hsum_ge : siteCut v₀ ≤ ∑ v : V, siteCut v :=
        single_le_sum (fun v _ => hsite_nonneg v) (mem_univ v₀)
      have hR1R : (R.card : ℝ) = 1 := by exact_mod_cast hR1
      calc
        (2 : ℝ) = 2 / 3 * 1 + 4 / 3 := by norm_num
        _ ≤ 2 / 3 * (R.card : ℝ) + siteCut v₀ := by rw [hR1R]; linarith
        _ ≤ 2 / 3 * (R.card : ℝ) + ∑ v : V, siteCut v := add_le_add_left hsum_ge _

#print axioms reservePoint_point

end

end RailBridge
