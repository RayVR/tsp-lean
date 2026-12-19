import ReserveCut
import MatchingDecomposition

/-!
# Rail choices with two or more single ends per site

Each reserve vertex needs its own port in a perfect matching.
The two ports of a rail can form a pair only if neither serves a reserve vertex.
-/

namespace RailBridge

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- A finite distribution on rail subsets follows from the matching matrix.
Each rail occurs with weight one third.
Each site has a positive even number of ports on the other rails. -/
theorem reserve_mixture
    (site : I × Bool → V)
    (hdeg : ∀ v, 3 ≤ reserveDegree site v)
    (hloop : ∀ i, site (i, false) ≠ site (i, true))
    (hbridge : ∀ g : V → Bool,
      (univ.filter fun i => g (site (i, false)) ≠ g (site (i, true))).card ≠ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (D : Ω → Finset I),
      (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w = 1) ∧
      (∀ w v, Even ((univ.filter fun p : I × Bool => site p = v ∧ p.1 ∉ D w).card)) ∧
      (∀ w v, 2 ≤ (univ.filter fun p : I × Bool => site p = v ∧ p.1 ∉ D w).card) ∧
      (∀ i, (∑ w, if i ∈ D w then μ w else 0) = 1 / 3) := by
  classical
  have hpoint : OddMatching.Point (reservePoint site) :=
    reservePoint_point site hdeg hloop hbridge
  rcases hpoint.mixture with ⟨Ω₀, hΩ₀, μ₀, M, hμ₀, hμ₀sum, hM, hval⟩
  let PΩ : Finset Ω₀ := univ.filter fun w => 0 < μ₀ w
  let μ : ↥PΩ → ℝ := fun w => μ₀ w.1
  let D : ↥PΩ → Finset I := fun w =>
    univ.filter fun i => M w.1 (.inl (i, false)) (.inl (i, true)) = 2
  have hpos (w : ↥PΩ) : 0 < μ w := (mem_filter.mp w.2).2
  have hsupp (w : ↥PΩ) (u z : (I × Bool) ⊕ (V × Bool)) (h2 : M w.1 u z = 2) :
      0 < reservePoint site u z := by
    rw [← hval u z]
    have hterm : 0 < μ₀ w.1 * M w.1 u z := by
      have hw : 0 < μ₀ w.1 := hpos w
      rw [h2]
      linarith
    exact lt_of_lt_of_le hterm (single_le_sum
      (fun j _ => mul_nonneg (hμ₀ j) ((hM j).nonneg u z)) (mem_univ w.1))
  have hrail_mem (w : ↥PΩ) (p : I × Bool) :
      p.1 ∈ D w ↔ M w.1 (.inl p) (.inl (p.1, !p.2)) = 2 := by
    rcases p with ⟨i, b⟩
    cases b with
    | false => simp [D]
    | true =>
      simp only [D, mem_filter, mem_univ, true_and, Bool.not_true]
      rw [(hM w.1).symm]
  have hμ_sum : ∑ w : ↥PΩ, μ w = 1 := by
    rw [sum_coe_sort PΩ μ₀, ← hμ₀sum]
    apply sum_subset (subset_univ PΩ)
    intro w _ hw
    have hle : μ₀ w ≤ 0 := not_lt.mp (by simpa [PΩ] using hw)
    exact le_antisymm hle (hμ₀ w)
  have hdummy_mate (w : ↥PΩ) (v : V) (t : Bool) :
      ∃ p : I × Bool,
        M w.1 (.inr (v, t)) (.inl p) = 2 ∧ site p = v ∧ p.1 ∉ D w := by
    obtain ⟨z, hz2, _⟩ := (hM w.1).exists_mate (.inr (v, t))
    have hzpos : 0 < reservePoint site (.inr (v, t)) z := hsupp w _ _ hz2
    cases z with
    | inr e =>
      simp [reservePoint] at hzpos
    | inl p =>
      have hsv : site p = v := by
        by_contra hne
        simp [reservePoint, hne] at hzpos
      have hnotD : p.1 ∉ D w := by
        intro hpD
        have hrm : M w.1 (.inl p) (.inl (p.1, !p.2)) = 2 := (hrail_mem w p).mp hpD
        obtain ⟨m, _, huniq⟩ := (hM w.1).exists_mate (.inl p)
        have h1 : .inr (v, t) = m := huniq _ (((hM w.1).symm _ _).trans hz2)
        have h2 : .inl (p.1, !p.2) = m := huniq _ hrm
        exact Sum.inr_ne_inl (h1.trans h2.symm)
      exact ⟨p, hz2, hsv, hnotD⟩
  refine ⟨↥PΩ, inferInstance, μ, D, fun w => (hpos w).le, hμ_sum, ?_, ?_, ?_⟩
  · intro w v
    let U : Finset (I × Bool) := univ.filter fun p : I × Bool => site p = v ∧ p.1 ∉ D w
    let inlEmb : (I × Bool) ↪ (I × Bool) ⊕ (V × Bool) := ⟨Sum.inl, Sum.inl_injective⟩
    let Uext : Finset ((I × Bool) ⊕ (V × Bool)) :=
      U.map inlEmb ∪ {Sum.inr (v, false), Sum.inr (v, true)}
    have hdisj : Disjoint (U.map inlEmb) ({Sum.inr (v, false), Sum.inr (v, true)} : Finset _) := by
      rw [disjoint_left]
      intro u hu1 hu2
      obtain ⟨p, _, rfl⟩ := mem_map.mp hu1
      simp [inlEmb] at hu2
    have hcard_ext : Uext.card = U.card + 2 := by
      rw [card_union_of_disjoint hdisj, card_map]
      simp
    have hcut_zero : cutWeight (M w.1) Uext = 0 := by
      unfold cutWeight crossWeight
      refine sum_eq_zero fun u hu => sum_eq_zero fun z hz => ?_
      rcases (hM w.1).entries u z with h0 | h2
      · exact h0
      · exfalso
        have hpos_rp : 0 < reservePoint site u z := hsupp w u z h2
        have hz_mem : z ∈ Uext := by
          rcases mem_union.mp hu with hu_port | hu_dum
          · obtain ⟨p, hpU, rfl⟩ := mem_map.mp hu_port
            dsimp only [inlEmb] at h2 hpos_rp
            have hpv : site p = v := (mem_filter.mp hpU).2.1
            have hpnotD : p.1 ∉ D w := (mem_filter.mp hpU).2.2
            cases z with
            | inr e =>
              have hev : v = e.1 := by
                by_cases hve : v = e.1
                · exact hve
                · exfalso
                  have hne'' : site p ≠ e.1 := by simpa [hpv] using hve
                  simp [reservePoint, hne''] at hpos_rp
              rcases e with ⟨ve, te⟩
              simp only at hev
              subst hev
              cases te <;> simp [Uext]
            | inl q =>
              have hnot_rail : q ≠ (p.1, !p.2) := by
                intro hq
                subst hq
                exact hpnotD ((hrail_mem w p).mpr h2)
              have hsq : site p = site q ∧ p ≠ q := by
                by_cases hs : site p = site q ∧ p ≠ q
                · exact hs
                · exfalso
                  simp [reservePoint, hnot_rail, hs] at hpos_rp
              have hqv : site q = v := hsq.1.symm.trans hpv
              have hqnotD : q.1 ∉ D w := by
                intro hqD
                have hrm : M w.1 (.inl q) (.inl (q.1, !q.2)) = 2 := (hrail_mem w q).mp hqD
                obtain ⟨m, _, huniq⟩ := (hM w.1).exists_mate (.inl q)
                have h1 : .inl p = m := huniq _ (((hM w.1).symm _ _).trans h2)
                have h2' : .inl (q.1, !q.2) = m := huniq _ hrm
                have hpq : p = (q.1, !q.2) := Sum.inl.inj (h1.trans h2'.symm)
                exact rail_ne_site site hloop q p hpq hsq.1.symm
              exact mem_union_left _ (mem_map.mpr
                ⟨q, mem_filter.mpr ⟨mem_univ q, hqv, hqnotD⟩, rfl⟩)
          · have hu_pair : u = .inr (v, false) ∨ u = .inr (v, true) := by
              simpa using hu_dum
            cases z with
            | inr e =>
              rcases hu_pair with rfl | rfl <;> simp [reservePoint] at hpos_rp
            | inl q =>
              have hqv : site q = v := by
                rcases hu_pair with rfl | rfl <;>
                  · by_cases hqs : site q = v
                    · exact hqs
                    · exfalso
                      simp [reservePoint, hqs] at hpos_rp
              have hqnotD : q.1 ∉ D w := by
                intro hqD
                have hrm : M w.1 (.inl q) (.inl (q.1, !q.2)) = 2 := (hrail_mem w q).mp hqD
                obtain ⟨m, _, huniq⟩ := (hM w.1).exists_mate (.inl q)
                have h1 : u = m := huniq _ (((hM w.1).symm _ _).trans h2)
                have h2' : .inl (q.1, !q.2) = m := huniq _ hrm
                rcases hu_pair with rfl | rfl <;> exact Sum.inr_ne_inl (h1.trans h2'.symm)
              exact mem_union_left _ (mem_map.mpr
                ⟨q, mem_filter.mpr ⟨mem_univ q, hqv, hqnotD⟩, rfl⟩)
        exact (mem_compl.mp hz) hz_mem
    have heven_ext : Even Uext.card := by
      apply Classical.byContradiction
      intro hodd
      have hge := (hM w.1).point.odd Uext (Nat.not_even_iff_odd.mp hodd)
      linarith
    change Even U.card
    rcases heven_ext with ⟨m, hm⟩
    refine ⟨m - 1, ?_⟩
    omega
  · intro w v
    obtain ⟨p₀, hp₀M, hp₀v, hp₀D⟩ := hdummy_mate w v false
    obtain ⟨p₁, hp₁M, hp₁v, hp₁D⟩ := hdummy_mate w v true
    have hne : p₀ ≠ p₁ := by
      intro h
      subst h
      obtain ⟨m, _, huniq⟩ := (hM w.1).exists_mate (.inl p₀)
      have h1 : .inr (v, false) = m := huniq _ (((hM w.1).symm _ _).trans hp₀M)
      have h2 : .inr (v, true) = m := huniq _ (((hM w.1).symm _ _).trans hp₁M)
      have hft : (false : Bool) = true := congrArg Prod.snd (Sum.inr.inj (h1.trans h2.symm))
      exact Bool.false_ne_true hft
    have hsub : ({p₀, p₁} : Finset (I × Bool)) ⊆
        univ.filter fun p : I × Bool => site p = v ∧ p.1 ∉ D w := by
      intro p hp
      rcases mem_insert.mp hp with hp0 | hp'
      · rw [hp0]
        exact mem_filter.mpr ⟨mem_univ p₀, hp₀v, hp₀D⟩
      · rw [mem_singleton.mp hp']
        exact mem_filter.mpr ⟨mem_univ p₁, hp₁v, hp₁D⟩
    have hpair_card : ({p₀, p₁} : Finset (I × Bool)).card = 2 := by
      simp [hne]
    exact hpair_card ▸ card_le_card hsub
  · intro i
    have hterm (w : ↥PΩ) :
        (if i ∈ D w then μ w else 0) =
          μ₀ w.1 * M w.1 (.inl (i, false)) (.inl (i, true)) / 2 := by
      rcases (hM w.1).entries (.inl (i, false)) (.inl (i, true)) with h0 | h2
      · have hi : i ∉ D w := by simp [D, h0]
        simp [hi, h0]
      · have hi : i ∈ D w := by simp [D, h2]
        simp [hi, h2, μ]
    simp_rw [hterm]
    rw [← sum_div, sum_coe_sort PΩ
      (fun w => μ₀ w * M w (.inl (i, false)) (.inl (i, true)))]
    have hfull :
        (∑ w ∈ PΩ, μ₀ w * M w (.inl (i, false)) (.inl (i, true))) =
          ∑ w : Ω₀, μ₀ w * M w (.inl (i, false)) (.inl (i, true)) := by
      apply sum_subset (subset_univ PΩ)
      intro w _ hw
      have hle : μ₀ w ≤ 0 := not_lt.mp (by simpa [PΩ] using hw)
      have hz : μ₀ w = 0 := le_antisymm hle (hμ₀ w)
      simp [hz]
    rw [hfull, hval]
    simp [reservePoint]
    norm_num

#print axioms reserve_mixture

end

end RailBridge
