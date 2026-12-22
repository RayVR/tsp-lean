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

/-- A split by `1/d` preserves the cut constraints. No metric cost increases. -/
theorem fixed_metric_split_step {d : ℕ} (hd : 0 < d)
    {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (hnn : ∀ u v, 0 ≤ w u v) (hscaled : NatScaled d w)
    (heven : EvenScaledCuts d w)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U)
    {v : V} (hv : 2 < degree w v) :
    ∃ w' : V → V → ℝ,
      (∀ u z, w' u z = w' z u) ∧
      (∀ u, w' u u = 0) ∧
      (∀ u z, 0 ≤ w' u z) ∧ NatScaled d w' ∧
      EvenScaledCuts d w' ∧
      (∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w' U) ∧
      (∑ u, ∑ z, w' u z) < (∑ u, ∑ z, w u z) ∧
      ∀ c : V → V → ℝ, (∀ x y, c x y = c y x) →
        (∀ x y z, c x z ≤ c x y + c y z) → objective c w' ≤ objective c w := by
  obtain ⟨a, b₀, hav, hb₀v, ha, hb₀, hunblocked₀⟩ :=
    exists_unblocked_split_pair hsym hnn hcut hv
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
  obtain ⟨w', hs, hzero, hp, hc, hsum, hcost, hi, hpaircut⟩ :=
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
  refine ⟨w', hs, hzero, hp, hi', ?_, hc, hsum, hcost⟩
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

/-- Even scaled cuts and the cut constraints give a subtour point on the same grid.
No symmetric metric cost increases. -/
theorem exists_fixed_subtour_of_cuts [Nontrivial V]
    {d : ℕ} (hd : 0 < d) {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hdiag : ∀ u, w u u = 0)
    (hnn : ∀ u v, 0 ≤ w u v) (hscaled : NatScaled d w)
    (heven : EvenScaledCuts d w)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧ NatScaled d x ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        (∀ u v z, c u z ≤ c u v + c v z) → objective c x ≤ objective c w := by
  obtain ⟨N, hN⟩ := scaled_total hscaled
  induction N using Nat.strong_induction_on generalizing w with
  | h N ih =>
    by_cases hdeg : ∀ v, degree w v = 2
    · exact ⟨w, ⟨hsym, hdiag, hnn, hdeg, hcut⟩, hscaled, fun _ _ _ ↦ le_rfl⟩
    · push_neg at hdeg
      obtain ⟨v, hvne⟩ := hdeg
      have hvproper : ({v} : Finset V) ≠ univ := by
        obtain ⟨u, huv⟩ := exists_ne v
        intro heq
        exact huv (mem_singleton.mp (heq.symm ▸ mem_univ u))
      have hvge : 2 ≤ degree w v := hcut {v} (singleton_nonempty v) hvproper
      have hv : 2 < degree w v := lt_of_le_of_ne hvge (Ne.symm hvne)
      obtain ⟨w', hsym', hdiag', hnn', hscaled', heven', hcut', hsum', hcost'⟩ :=
        fixed_metric_split_step hd hsym hdiag hnn hscaled heven hcut hv
      obtain ⟨N', hN'⟩ := scaled_total hscaled'
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      have hNltR : (N' : ℝ) < N := by
        rw [← hN', ← hN]
        exact mul_lt_mul_of_pos_left hsum' hdR
      have hNlt : N' < N := by exact_mod_cast hNltR
      obtain ⟨x, hx, hxscaled, hxcost⟩ :=
        ih N' hNlt hsym' hdiag' hnn' hscaled' heven' hcut' hN'
      refine ⟨x, hx, hxscaled, ?_⟩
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
  obtain ⟨x, hx, hxscaled, hcost⟩ :=
    exists_fixed_subtour_of_cuts hd hwsym hwdiag hwnn hwscaled hweven hwcut
  refine ⟨x, hx, hxscaled, ?_⟩
  intro c hcsym hcdiag hctri
  calc
    objective c x ≤ objective c w := hcost c hcsym hctri
    _ = objective (fun u v ↦ c (pi u) (pi v)) y := objective_contract pi c y hcdiag

#print axioms evenScaledCuts_of_feasible
#print axioms fixed_metric_split_step
#print axioms exists_fixed_subtour_of_cuts
#print axioms natScaled_contract
#print axioms exists_fixed_contracted_of_surjective

end

end PairMeanCost
