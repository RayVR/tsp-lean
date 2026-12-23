import FixedLift.Optimal

/-!
# Fixed-denominator metric contraction

Use one denominator unit for each split. The denominator stays fixed.
No symmetric metric objective can increase.
-/

namespace PairMeanCost

open Finset FractionalCuts
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each entry becomes a natural number after multiplication by `d`. -/
def NatScaled (d : ℕ) (w : V → V → ℝ) : Prop :=
  ∀ u v, ∃ k : ℕ, (d : ℝ) * w u v = k

/-- Each scaled cut has even integral weight. -/
def EvenScaledCuts (d : ℕ) (w : V → V → ℝ) : Prop :=
  ∀ U : Finset V, ∃ k : ℕ, Even k ∧ (d : ℝ) * cutWeight w U = k

private theorem scaled_cut {d : ℕ} {w : V → V → ℝ}
    (hscaled : NatScaled d w) (U : Finset V) :
    ∃ k : ℕ, (d : ℝ) * cutWeight w U = k := by
  choose m hm using hscaled
  refine ⟨∑ u ∈ U, ∑ v ∈ Uᶜ, m u v, ?_⟩
  unfold cutWeight crossWeight
  simp_rw [Finset.mul_sum, hm, Nat.cast_sum]

omit [Fintype V] [DecidableEq V] in
private theorem scaled_sum {d : ℕ} {w : V → V → ℝ}
    (hscaled : NatScaled d w) (u : V) (S : Finset V) :
    ∃ k : ℕ, (d : ℝ) * ∑ v ∈ S, w u v = k := by
  choose m hm using hscaled
  refine ⟨∑ v ∈ S, m u v, ?_⟩
  simp_rw [Finset.mul_sum, hm, Nat.cast_sum]

omit [Fintype V] in
private theorem scaled_cross_self_even {d : ℕ} {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (hscaled : NatScaled d w) (U : Finset V) :
    ∃ k : ℕ, (d : ℝ) * crossWeight w U U = 2 * k := by
  unfold crossWeight
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := scaled_sum hscaled a S
    have hsymSum : (∑ u ∈ S, w u a) = ∑ u ∈ S, w a u :=
      sum_congr rfl fun u _ ↦ hsym u a
    refine ⟨m + k, ?_⟩
    rw [sum_insert ha, sum_insert ha, hdiag a, zero_add]
    simp_rw [sum_insert ha]
    rw [sum_add_distrib, hsymSum, mul_add, mul_add, hm, hk]
    push_cast
    ring

/-- Feasibility and scaled entries make each scaled cut even. -/
theorem evenScaledCuts_of_feasible {d : ℕ} {w : V → V → ℝ}
    (hw : SubtourFeasible w) (hscaled : NatScaled d w) : EvenScaledCuts d w := by
  intro U
  obtain ⟨m, hm⟩ := scaled_cross_self_even hw.symm hw.diag_zero hscaled U
  have hcut := cutWeight_eq_two_mul_card_sub hw.row_sum U
  have hnn : 0 ≤ cutWeight w U := by
    unfold cutWeight crossWeight
    exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hw.nonneg u v
  have hleR : (m : ℝ) ≤ (d * U.card : ℕ) := by
    push_cast
    have hprod : 0 ≤ (d : ℝ) * cutWeight w U :=
      mul_nonneg (Nat.cast_nonneg d) hnn
    nlinarith [hprod]
  have hle : m ≤ d * U.card := by exact_mod_cast hleR
  refine ⟨2 * (d * U.card - m), even_two_mul _, ?_⟩
  rw [hcut, mul_sub, hm, Nat.cast_mul, Nat.cast_sub hle]
  push_cast
  ring

private theorem strict_cut_slack {d : ℕ} (hd : 0 < d)
    {w : V → V → ℝ} (heven : EvenScaledCuts d w)
    (U : Finset V) (hstrict : 2 < cutWeight w U) :
    2 + 2 / (d : ℝ) ≤ cutWeight w U := by
  obtain ⟨k, hkeven, hk⟩ := heven U
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlt : 2 * (d : ℝ) < (k : ℝ) := by
    rw [← hk]
    nlinarith
  have hltN : 2 * d < k := by exact_mod_cast hlt
  obtain ⟨t, ht⟩ := hkeven
  have hleN : 2 * d + 2 ≤ k := by omega
  have hleR : ((2 * d + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hleN
  rw [← hk] at hleR
  calc
    2 + 2 / (d : ℝ) = ((2 * d + 2 : ℕ) : ℝ) / d := by
      push_cast
      field_simp
    _ ≤ ((d : ℝ) * cutWeight w U) / d := div_le_div_of_nonneg_right hleR hdR.le
    _ = cutWeight w U := by field_simp

omit [Fintype V] [DecidableEq V] in
theorem natScaled_of_int
    {d : ℕ} {w : V → V → ℝ}
    (hnn : ∀ u v, 0 ≤ w u v)
    (hint : ∀ u v, ∃ k : ℤ, (d : ℝ) * w u v = k) :
    NatScaled d w := by
  intro u v
  obtain ⟨k, hk⟩ := hint u v
  have hk0 : 0 ≤ k := by
    exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by
      rw [← hk]
      exact mul_nonneg (Nat.cast_nonneg d) (hnn u v))
  refine ⟨k.toNat, ?_⟩
  rw [hk]
  exact_mod_cast (Int.toNat_of_nonneg hk0).symm

private theorem even_of_real_even_shift {k k' : ℕ} (hk : Even k)
    (hshift : ∃ q : ℤ, (k' : ℝ) = (k : ℝ) + 2 * (q : ℝ)) : Even k' := by
  obtain ⟨q, hq⟩ := hshift
  have hqZ : (k' : ℤ) = (k : ℤ) + 2 * q := by exact_mod_cast hq
  rw [Nat.even_iff] at hk ⊢
  omega

/-- Select the first arm. A split by `1/d` preserves all cut bounds and does not increase any metric cost. -/
theorem fixed_metric_split_step {d : ℕ} (hd : 0 < d)
    {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (hnn : ∀ u v, 0 ≤ w u v) (hscaled : NatScaled d w)
    (heven : EvenScaledCuts d w)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U)
    {v : V} (hv : 2 < degree w v) {a : V} (hav : a ≠ v) (ha : 0 < w v a) :
    ∃ w' : V → V → ℝ,
      (∀ u z, w' u z = w' z u) ∧
      (∀ u, w' u u = 0) ∧
      (∀ u z, 0 ≤ w' u z) ∧ NatScaled d w' ∧
      EvenScaledCuts d w' ∧
      (∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w' U) ∧
      (∑ u, ∑ z, w' u z) < (∑ u, ∑ z, w u z) ∧
      (∀ c : V → V → ℝ, (∀ x y, c x y = c y x) →
        (∀ x y z, c x z ≤ c x y + c y z) → objective c w' ≤ objective c w) ∧
      (∀ i, degree w' i = degree w i ∨ degree w' i = degree w i - 2 * (1 / d)) ∧
      (∀ i, w' v i ≤ w v i) ∧ w' v a + 1 / d ≤ w v a ∧
      ∀ u, u ≠ v → w v u = 0 → ∀ i, w' u i = w u i := by
  obtain ⟨b₀, hb₀v, hb₀, hunblocked₀⟩ :=
    exists_unblocked_split_partner hsym hnn hcut hv hav ha
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let eps : ℝ := 1 / d
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hdeps : (d : ℝ) * eps = 1 := by
    dsimp only [eps]
    field_simp
  have htwoeps : 2 / (d : ℝ) = 2 * eps := by
    dsimp only [eps]
    ring
  have hva : v ≠ a := hav.symm
  have harm (i : V) (hi : 0 < w v i) : eps ≤ w v i := by
    obtain ⟨k, hk⟩ := hscaled v i
    have hkpos : 0 < k := by
      exact_mod_cast (show (0 : ℝ) < (k : ℝ) by rw [← hk]; exact mul_pos hdR hi)
    have h : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [← hk,mul_comm] at h
    exact (div_le_iff₀ hdR).2 h
  have hrefine : ∃ b : V, b ≠ v ∧ 0 < w v b ∧
      (∀ A : Finset V, v ∉ A → a ∈ A → b ∈ A → 2 < cutWeight w A) ∧
      (a ≠ b ∨ 2 * eps ≤ w v a) := by
    by_cases hab₀ : a = b₀
    · subst b₀
      by_cases htwo : 2 * eps ≤ w v a
      · exact ⟨a, hav, ha, hunblocked₀, Or.inr htwo⟩
      · have hother : ∃ b : V, b ≠ v ∧ b ≠ a ∧ 0 < w v b := by
          by_contra hno
          push_neg at hno
          have hdeg : degree w v = w v a := by
            unfold degree cutWeight crossWeight
            rw [sum_singleton]
            refine sum_eq_single_of_mem a (by simpa using hav) ?_
            intro b hb hba
            have hbv : b ≠ v := by simpa using hb
            exact le_antisymm (hno b hbv hba) (hnn v b)
          rw [hdeg] at hv
          have hepsle : eps ≤ 1 := by
            dsimp only [eps]
            rw [div_le_one hdR]
            exact_mod_cast hd
          linarith
        obtain ⟨b, hbv, hba, hb⟩ := hother
        refine ⟨b, hbv, hb, ?_, Or.inl hba.symm⟩
        intro A hvA haA _
        exact hunblocked₀ A hvA haA haA
    · exact ⟨b₀, hb₀v, hb₀, hunblocked₀, Or.inl hab₀⟩
  obtain ⟨b, hbv, hb, hunblocked, hpair⟩ := hrefine
  have hvb : v ≠ b := hbv.symm
  have hslack (U : Finset V) (hv : v ∉ U) (ha : a ∈ U) (hb : b ∈ U) :
      2 + 2 * eps ≤ cutWeight w U := by
    rw [← htwoeps]
    exact strict_cut_slack hd heven U (hunblocked U hv ha hb)
  obtain ⟨w', hs, hzero, hp, hc, hsum, hcost, hi, hpaircut, hchange⟩ :=
    metric_split_by hsym hdiag hnn hcut hva hvb heps (harm a ha) (harm b hb) hpair hslack
  have hi' : NatScaled d w' := by
    apply natScaled_of_int hp
    intro u z
    obtain ⟨k, hk⟩ := hscaled u z
    obtain ⟨l, hl⟩ := hi u z
    refine ⟨k + l, ?_⟩
    rw [hl,mul_add, hk, ← mul_assoc, hdeps, one_mul]
    push_cast
    rfl
  refine ⟨w', hs, hzero, hp, hi', ?_, hc, hsum, hcost, fun i ↦ hpaircut {i}, hchange⟩
  intro U
  obtain ⟨k, hev, hk⟩ := heven U
  rcases hpaircut U with h | h
  · exact ⟨k, hev, by rw [h, hk]⟩
  obtain ⟨l, hl⟩ := scaled_cut hi' U
  refine ⟨l, even_of_real_even_shift hev ⟨-1, ?_⟩, hl⟩
  rw [← hl,h,mul_sub,hk, mul_left_comm (d : ℝ),hdeps]
  norm_num
  ring

omit [DecidableEq V] in
private theorem scaled_total {d : ℕ} {w : V → V → ℝ}
    (hscaled : NatScaled d w) :
    ∃ N : ℕ, (d : ℝ) * (∑ u, ∑ v, w u v) = N := by
  choose m hm using hscaled
  refine ⟨∑ u, ∑ v, m u v, ?_⟩
  simp_rw [Finset.mul_sum, hm, Nat.cast_sum]

private theorem select_excess {d : ℕ} {w : V → V → ℝ}
    (hdiag : ∀ u, w u u = 0) (hnn : ∀ u v, 0 ≤ w u v) (hscaled : NatScaled d w)
    {v : V} (hv : 2 < degree w v) (m : V → ℕ) :
    ∃ a : V, a ≠ v ∧ 0 < w v a ∧
      ((∀ i, d * w v i ≤ m i) ∨ (m a : ℝ) + 1 ≤ d * w v a) := by
  by_cases h : ∀ i, d * w v i ≤ m i
  · obtain ⟨a, hav, ha⟩ := degree_pos_neighbor hnn (by linarith : 0 < degree w v)
    exact ⟨a, hav, ha, .inl h⟩
  push_neg at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨k, hk⟩ := hscaled v a
  have ha' : 0 < w v a := pos_of_mul_pos_right
    ((Nat.cast_nonneg (m a)).trans_lt ha) (Nat.cast_nonneg d)
  have hav : a ≠ v := by rintro rfl; simp [hdiag] at ha'
  rw [hk] at ha
  have hlt : m a < k := by exact_mod_cast ha
  refine ⟨a, hav, ha', .inr ?_⟩
  rw [hk]
  exact_mod_cast (Nat.succ_le_of_lt hlt)

private theorem excess_after_split {d : ℕ} (hd : 0 < d) {p q : V → ℝ}
    (m : V → ℕ) (hle : ∀ i, q i ≤ p i)
    {a : V} (hcut : q a + 1 / (d : ℝ) ≤ p a)
    (hchoose : (∀ i, d * p i ≤ m i) ∨ (m a : ℝ) + 1 ≤ d * p a) :
    (∀ i, d * q i ≤ m i) ∨
      (∑ i, max ((d : ℝ) * q i - m i) 0) + 1 ≤
        ∑ i, max ((d : ℝ) * p i - m i) 0 := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hs (i : V) := mul_le_mul_of_nonneg_left (hle i) hp.le
  rcases hchoose with h | h
  · exact .inl fun i => (hs i).trans (h i)
  right
  rw [← sum_erase_add univ _ (mem_univ a), ← sum_erase_add univ
    (fun i => max ((d : ℝ) * p i - m i) 0) (mem_univ a),add_assoc]
  apply add_le_add
  · exact sum_le_sum fun i _ => max_le_max (sub_le_sub (hs i) le_rfl) le_rfl
  have he := mul_le_mul_of_nonneg_left hcut hp.le
  rw [mul_add,mul_one_div_cancel hp.ne'] at he
  rw [max_eq_left (by linarith : 0 ≤ (d : ℝ) * p a - m a)]
  rcases le_total 0 ((d : ℝ) * q a - m a) with heq | heq
  · rw [max_eq_left heq]
    linarith
  rw [max_eq_right heq]
  linarith

/-- Select rows with no positive edge to a vertex of degree above two.
Each two excess units of degree pay for one unit above the specified entry limits.
All limits hold at the same subtour point. No symmetric metric cost increases. -/
theorem exists_fixed_subtour_of_cuts [Nontrivial V]
    {d : ℕ} (hd : 0 < d) {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (hnn : ∀ u v, 0 ≤ w u v) (hscaled : NatScaled d w)
    (heven : EvenScaledCuts d w)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U)
    (F : Finset V) (m : V → V → ℕ)
    (hsep : ∀ v, 2 < degree w v → ∀ u ∈ F, w v u = 0)
    (hbudget : ∀ v ∈ F, 2 * (∑ i, max ((d : ℝ) * w v i - m v i) 0) + 2 * d ≤
      (d : ℝ) * degree w v) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧ NatScaled d x ∧
      (∀ v ∈ F, ∀ i, d * x v i ≤ m v i) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∀ u v z, c u z ≤ c u v + c v z) → objective c x ≤ objective c w := by
  obtain ⟨N, hN⟩ := scaled_total hscaled
  induction N using Nat.strong_induction_on generalizing w with
  | h N ih =>
    by_cases hdeg : ∀ v, degree w v = 2
    · refine ⟨w, ⟨hsym, hdiag, hnn, hdeg, hcut⟩, hscaled, ?_, fun _ _ _ ↦ le_rfl⟩
      intro v hv i
      have hsum := hbudget v hv
      rw [hdeg v] at hsum
      have hle := single_le_sum (s := univ)
        (f := fun j => max ((d : ℝ) * w v j - m v j) 0)
        (fun _ _ => le_max_right _ _) (mem_univ i)
      linarith only [hsum, hle, le_max_left ((d : ℝ) * w v i - m v i) 0]
    · push_neg at hdeg
      obtain ⟨v, hvne⟩ := hdeg
      have hvproper : ({v} : Finset V) ≠ univ := by
        obtain ⟨u, huv⟩ := exists_ne v
        intro heq
        exact huv (mem_singleton.mp (heq.symm ▸ mem_univ u))
      have hvge : 2 ≤ degree w v := hcut {v} (singleton_nonempty v) hvproper
      have hv : 2 < degree w v := lt_of_le_of_ne hvge (Ne.symm hvne)
      obtain ⟨a, hav, ha, hchoice⟩ := select_excess hdiag hnn hscaled hv (m v)
      obtain ⟨w', hsym', hdiag', hnn', hscaled', heven', hcut', hsum', hcost', hdeg', hdec, hfirst, hsame⟩ :=
        fixed_metric_split_step hd hsym hdiag hnn hscaled heven hcut hv hav ha
      obtain ⟨N', hN'⟩ := scaled_total hscaled'
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      have hNltR : (N' : ℝ) < N := by
        rw [← hN', ← hN]
        exact mul_lt_mul_of_pos_left hsum' hdR
      have hNlt : N' < N := by exact_mod_cast hNltR
      have hdrop (u) : degree w' u ≤ degree w u := by
        rcases hdeg' u with h|h
        · exact h.le
        rw [h]
        exact sub_le_self _ (by positivity)
      have hguard : ∀ z, 2 < degree w' z → ∀ u ∈ F, w' z u = 0 := by
        intro z hz u hu
        have hz0 := hsep z (hz.trans_le (hdrop z)) u hu
        by_cases huv : u = v
        · subst u
          rw [hsym' z v]
          exact le_antisymm ((hdec z).trans_eq ((hsym v z).trans hz0)) (hnn' _ _)
        rw [hsym' z u, hsame u huv (hsep v hv u hu), hsym u z, hz0]
      have hnew : ∀ u ∈ F, 2 * (∑ i, max ((d : ℝ) * w' u i - m u i) 0) + 2 * d ≤
          (d : ℝ) * degree w' u := by
        intro u hu
        by_cases huv : u = v
        · subst u
          rcases excess_after_split hd (m v) hdec hfirst hchoice with hsmall | hsave
          · have hz (i) : max ((d : ℝ) * w' v i - m v i) 0 = 0 :=
              max_eq_right (sub_nonpos.mpr (hsmall i))
            simp_rw [hz, sum_const_zero, mul_zero, zero_add]
            rw [mul_comm (2 : ℝ)]
            exact mul_le_mul_of_nonneg_left (hcut' {v} (singleton_nonempty _) hvproper)
              (Nat.cast_nonneg d)
          have hlim := hbudget v hu
          have hmul : (d : ℝ) * degree w v ≤ d * degree w' v + 2 := by
            rcases hdeg' v with h | h
            · rw [h]; linarith
            rw [h]
            field_simp
            linarith
          linarith only [hlim, hsave, hmul]
        have he := hsame u huv (hsep v hv u hu)
        have hdge : degree w' u = degree w u := by
          simp only [degree, cutWeight, crossWeight, sum_singleton, he]
        simp_rw [he, hdge]
        exact hbudget u hu
      obtain ⟨x, hx, hxscaled, hcap, hxcost⟩ :=
        ih N' hNlt hsym' hdiag' hnn' hscaled' heven' hcut' hguard hnew hN'
      refine ⟨x, hx, hxscaled, hcap, ?_⟩
      intro c hcsym hctri
      exact (hxcost c hcsym hctri).trans (hcost' c hcsym hctri)

omit [Fintype V] in
/-- Contraction preserves a common denominator. -/
theorem natScaled_contract
    {U : Type} [Fintype U] [DecidableEq U]
    {d : ℕ} (pi : U → V) {y : U → U → ℝ} (hy : NatScaled d y) :
    NatScaled d (contract pi y) := by
  intro i j
  by_cases hij : i = j
  · subst j
    exact ⟨0, by simp [contract]⟩
  · choose m hm using hy
    refine ⟨∑ u ∈ univ.filter (fun u ↦ pi u = i),
        ∑ v ∈ univ.filter (fun v ↦ pi v = j), m u v, ?_⟩
    simp only [contract, hij, ↓reduceIte]
    simp_rw [Finset.mul_sum, hm, Nat.cast_sum]

/-- The limits apply after the contraction, in units of `1/d`. -/
theorem fixed_contraction_with_limits
    {U : Type} [Fintype U] [DecidableEq U]
    [Nontrivial V] {d : ℕ} (hd : 0 < d)
    {pi : U → V} (hpi : Function.Surjective pi)
    {y : U → U → ℝ} (hy : SubtourFeasible y) (hyscaled : NatScaled d y)
    (F : Finset V) (m : V → V → ℕ)
    (hsep : ∀ v, 2 < degree (contract pi y) v → ∀ u ∈ F, contract pi y v u = 0)
    (hbudget : ∀ v ∈ F, 2 * (∑ i, max ((d : ℝ) * contract pi y v i - m v i) 0) + 2 * d ≤
      (d : ℝ) * degree (contract pi y) v) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧ NatScaled d x ∧
      (∀ v ∈ F, ∀ i, d * x v i ≤ m v i) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        objective c x ≤ objective (fun u v ↦ c (pi u) (pi v)) y := by
  let w := contract pi y
  have hwsym : ∀ i j, w i j = w j i := contract_symm pi hy.symm
  have hwdiag : ∀ i, w i i = 0 := contract_diag pi y
  have hwnn : ∀ i j, 0 ≤ w i j := contract_nonneg pi hy.nonneg
  have hwscaled : NatScaled d w := natScaled_contract pi hyscaled
  have hyeven : EvenScaledCuts d y := evenScaledCuts_of_feasible hy hyscaled
  have hweven : EvenScaledCuts d w := by
    intro S
    rw [cutWeight_contract]
    exact hyeven (univ.filter fun u ↦ pi u ∈ S)
  have hwcut : ∀ S : Finset V, S.Nonempty → S ≠ univ → 2 ≤ cutWeight w S :=
    contract_cut_ge hpi hy.subtour
  obtain ⟨x, hx, hxscaled, hcap, hcost⟩ :=
    exists_fixed_subtour_of_cuts hd hwsym hwdiag hwnn hwscaled hweven hwcut
      F m hsep hbudget
  refine ⟨x, hx, hxscaled, hcap, ?_⟩
  intro c hcsym hcdiag hctri
  calc
    objective c x ≤ objective c w := hcost c hcsym hctri
    _ = objective (fun u v ↦ c (pi u) (pi v)) y := objective_contract pi c y hcdiag

/-- A surjective metric contraction preserves a common denominator.
The new subtour point costs no more for each symmetric metric. -/
theorem exists_fixed_contracted_of_surjective
    {U : Type} [Fintype U] [DecidableEq U]
    [Nontrivial V] {d : ℕ} (hd : 0 < d)
    {pi : U → V} (hpi : Function.Surjective pi)
    {y : U → U → ℝ} (hy : SubtourFeasible y) (hyscaled : NatScaled d y) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧ NatScaled d x ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        objective c x ≤ objective (fun u v ↦ c (pi u) (pi v)) y := by
  obtain ⟨x, hx, hscaled, _, hcost⟩ :=
    fixed_contraction_with_limits hd hpi hy hyscaled ∅ (fun _ _ => 0) (by simp) (by simp)
  exact ⟨x, hx, hscaled, hcost⟩

#print axioms fixed_contraction_with_limits
#print axioms evenScaledCuts_of_feasible
#print axioms fixed_metric_split_step
#print axioms exists_fixed_subtour_of_cuts
#print axioms natScaled_contract
#print axioms exists_fixed_contracted_of_surjective

end

end PairMeanCost
