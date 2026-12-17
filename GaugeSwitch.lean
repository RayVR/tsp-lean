import GaugeAlternating
import SwitchLower

namespace GaugeSwitch

section RealShortObstruction

variable {V : Type*}

/-- Each negative closed walk gives a simple negative closed walk without crossings. -/
theorem exists_simple_nonCrossing_negative_walk [DecidableEq V]
    (wt : V × Bool → V × Bool → ℝ)
    (hwt : ∀ u v : V × Bool, GaugePaths.gaugeAdj u v →
      wt (GaugeAlternating.flipVertex v) (GaugeAlternating.flipVertex u) = wt u v) :
    ∀ (n : ℕ) {v : V × Bool}
      (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      w.length ≤ n → w.weight wt < 0 →
      ∃ (u : V × Bool) (w' : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u u),
        2 ≤ w'.length ∧ Even w'.length ∧
        GaugeAlternating.IsSimpleClosedWalk w' ∧ GaugeAlternating.IsNonCrossing w' ∧
        w'.length ≤ w.length ∧ w'.weight wt < 0
  | 0, _, w, hle, hneg => by
    have h0 : w.length = 0 := by omega
    have hz : w.weight wt = 0 :=
      GaugeAlternating.walk_weight_eq_zero_of_length_eq_zero wt w h0
    linarith
  | n + 1, v, w, hle, hneg => by
    have hpos : 1 ≤ w.length := by
      by_contra hlt
      have h0 : w.length = 0 := by omega
      have hz : w.weight wt = 0 :=
        GaugeAlternating.walk_weight_eq_zero_of_length_eq_zero wt w h0
      linarith
    have hstep :
        ∀ {u₁ u₂ : V × Bool}
          (w₁ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₁ u₁)
          (w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₂ u₂),
          1 ≤ w₁.length → 1 ≤ w₂.length →
          w₁.length + w₂.length = w.length →
          w₁.weight wt + w₂.weight wt = w.weight wt →
          ∃ (u : V × Bool) (w' : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u u),
            2 ≤ w'.length ∧ Even w'.length ∧
            GaugeAlternating.IsSimpleClosedWalk w' ∧ GaugeAlternating.IsNonCrossing w' ∧
            w'.length ≤ w.length ∧ w'.weight wt < 0 := by
      intro u₁ u₂ w₁ w₂ h1pos h2pos hsumlen hsumwt
      have h1lt : w₁.length ≤ n := by omega
      have h2lt : w₂.length ≤ n := by omega
      have hneg_or : w₁.weight wt < 0 ∨ w₂.weight wt < 0 := by
        by_contra hboth
        push_neg at hboth
        linarith
      rcases hneg_or with h1 | h2
      · rcases exists_simple_nonCrossing_negative_walk wt hwt n w₁ h1lt h1 with
          ⟨u, w', h2le, heven, hsimp, hnc, hle', hneg'⟩
        exact ⟨u, w', h2le, heven, hsimp, hnc, by omega, hneg'⟩
      · rcases exists_simple_nonCrossing_negative_walk wt hwt n w₂ h2lt h2 with
          ⟨u, w', h2le, heven, hsimp, hnc, hle', hneg'⟩
        exact ⟨u, w', h2le, heven, hsimp, hnc, by omega, hneg'⟩
    by_cases hsimple : GaugeAlternating.IsSimpleClosedWalk w
    · by_cases hnc : GaugeAlternating.IsNonCrossing w
      · exact ⟨v, w, GaugeAlternating.closed_walk_two_le_length w hpos,
          GaugeAlternating.closed_walk_even_length w, hsimple, hnc, le_rfl, hneg⟩
      · rcases GaugeAlternating.split_of_not_nonCrossing wt hwt w hsimple hnc with
          ⟨_, _, w₁, w₂, h1pos, h2pos, hsumlen, hsumwt⟩
        exact hstep w₁ w₂ h1pos h2pos hsumlen hsumwt
    · rcases GaugeAlternating.split_closed_walk_of_not_simple wt w hsimple with
        ⟨_, w₁, w₂, h1pos, h2pos, hsumlen, hsumwt⟩
      exact hstep w₁ w₂ h1pos h2pos hsumlen hsumwt

/-- On `n ≥ 4` vertices, symmetric real intervals have a potential if and only if no short non-crossing walk is negative. -/
theorem interval_exists_real_iff_no_short_simple_negative_walk_symm [Fintype V]
    {l u : V → V → ℝ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i)
    (hcard : 4 ≤ Fintype.card V) :
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          2 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V - 4 ∧ Even w.length ∧
          GaugeAlternating.IsSimpleClosedWalk w ∧ GaugeAlternating.IsNonCrossing w ∧
          w.weight (GaugeIntervals.intervalWeight l u) < 0 := by
  classical
  rw [GaugeIntervals.exists_potential_iff_feasible hl hu,
    PotentialPaths.feasible_iff_no_negative_closed_walk]
  unfold PotentialPaths.HasNegativeClosedWalk
  rw [GaugePaths.card_prod_bool]
  constructor
  · intro hno ⟨v, w, hw2, hwlen, _, _, _, hwneg⟩
    exact hno ⟨v, w, by omega, by omega, hwneg⟩
  · intro hno ⟨v₀, w₀, _, _, hw₀neg⟩
    rcases exists_simple_nonCrossing_negative_walk (GaugeIntervals.intervalWeight l u)
        (GaugeAlternating.intervalWeight_flipVertex_symm hl hu) w₀.length w₀ le_rfl hw₀neg with
      ⟨v, w, hw2, hweven, hwsimple, hwnc, _, hwneg⟩
    have hwshort : w.length ≤ 2 * Fintype.card V - 4 := by
      rcases GaugeAlternating.noncrossing_simple_closed_walk_length_bound w (by omega)
          hwsimple hwnc with h1 | h2 <;> omega
    exact hno ⟨v, w, hw2, hwshort, hweven, hwsimple, hwnc, hwneg⟩

/-- On `n ≥ 4` vertices, a symmetric real table has an `ε`-potential if and only if no short non-crossing walk is negative. -/
theorem gauge_exists_real_iff_no_short_simple_negative_walk_symm [Fintype V]
    {c : V → V → ℝ} {ε : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hcard : 4 ≤ Fintype.card V) :
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          2 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V - 4 ∧ Even w.length ∧
          GaugeAlternating.IsSimpleClosedWalk w ∧ GaugeAlternating.IsNonCrossing w ∧
          w.weight (GaugePaths.gaugeWeight c ε) < 0 := by
  have hl : ∀ i j : V, i ≠ j → c i j - ε = c j i - ε := fun i j hij => by rw [hc i j hij]
  have hu : ∀ i j : V, i ≠ j → c i j + ε = c j i + ε := fun i j hij => by rw [hc i j hij]
  have hwt : GaugeIntervals.intervalWeight (fun i j => c i j - ε) (fun i j => c i j + ε) =
      GaugePaths.gaugeWeight c ε := by
    funext x y
    exact GaugeIntervals.intervalWeight_eq_gaugeWeight c ε x y
  have hpot :
      (∃ p : V → ℝ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε) ↔
        (∃ p : V → ℝ, ∀ i j : V, i ≠ j →
          c i j - ε ≤ p i + p j ∧ p i + p j ≤ c i j + ε) := by
    constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, fun i j hij => ?_⟩
    · have h := abs_le.mp (hp i j hij)
      constructor <;> linarith
    · have h := hp i j hij
      rw [abs_le]
      constructor <;> linarith
  rw [hpot, interval_exists_real_iff_no_short_simple_negative_walk_symm hl hu hcard, hwt]

end RealShortObstruction

section WalkSwitchBound

variable {V : Type*}

private theorem end_mem_support {U : Type*} {adj : U → U → Prop} {u v : U}
    (p : PotentialPaths.Walk adj u v) : v ∈ p.support := by
  induction p with
  | nil v => simp [PotentialPaths.Walk.support]
  | cons _ q ih => exact List.mem_cons_of_mem _ ih

private theorem end_mem_support_tail {U : Type*} {adj : U → U → Prop} {u v : U}
    (p : PotentialPaths.Walk adj u v) (hpos : 1 ≤ p.length) :
    v ∈ p.support.tail := by
  cases p with
  | nil _ => simp [PotentialPaths.Walk.length] at hpos
  | cons _ q =>
    simpa [PotentialPaths.Walk.support] using end_mem_support q

private theorem support_eq_cons_tail {U : Type*} {adj : U → U → Prop} {u v : U}
    (p : PotentialPaths.Walk adj u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private theorem append_support_tail {U : Type*} {adj : U → U → Prop} {u v z : U}
    (p : PotentialPaths.Walk adj u v) (q : PotentialPaths.Walk adj v z) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  induction p with
  | nil _ => simp [PotentialPaths.Walk.append, PotentialPaths.Walk.support]
  | @cons a b _ _ p' ih =>
    simp only [PotentialPaths.Walk.append, PotentialPaths.Walk.support, List.tail_cons]
    rw [support_eq_cons_tail (p'.append q), ih, support_eq_cons_tail p', List.cons_append]
    rfl

private theorem snoc_support_tail {U : Type*} {adj : U → U → Prop} {u v z : U}
    (p : PotentialPaths.Walk adj u v) (h : adj v z) :
    (p.snoc h).support.tail = p.support.tail ++ [z] := by
  simpa [PotentialPaths.Walk.snoc, PotentialPaths.Walk.support] using
    append_support_tail p (.cons h (.nil z))

private theorem walk_split_at_prefix {U : Type*} {adj : U → U → Prop}
    {α : Type*} [AddCommMonoid α] (wt : U → U → α) {u z : U}
    (p : PotentialPaths.Walk adj u z) :
    ∀ (k : ℕ) (_hk : k ≤ p.length),
      ∃ (x : U) (p₁ : PotentialPaths.Walk adj u x) (p₂ : PotentialPaths.Walk adj x z),
        p₁.length = k ∧
        p₁.length + p₂.length = p.length ∧
        p₁.weight wt + p₂.weight wt = p.weight wt ∧
        p.support.tail = p₁.support.tail ++ p₂.support.tail := by
  induction p with
  | nil v =>
    intro k hk
    have hk0 : k = 0 := by simp [PotentialPaths.Walk.length] at hk; omega
    subst hk0
    exact ⟨v, .nil v, .nil v, rfl, rfl, by simp [PotentialPaths.Walk.weight],
      by simp [PotentialPaths.Walk.support]⟩
  | @cons a b d h q ih =>
    intro k hk
    cases k with
    | zero =>
      exact ⟨a, .nil a, .cons h q, rfl, by simp [PotentialPaths.Walk.length],
        by simp [PotentialPaths.Walk.weight], by simp [PotentialPaths.Walk.support]⟩
    | succ k' =>
      have hk' : k' ≤ q.length := by
        simp [PotentialPaths.Walk.length] at hk
        omega
      rcases ih k' hk' with ⟨x, q₁, q₂, hlen1, hsumlen, hsumwt, hsup⟩
      refine ⟨x, .cons h q₁, q₂, ?_, ?_, ?_, ?_⟩
      · simp [PotentialPaths.Walk.length, hlen1]
      · simp [PotentialPaths.Walk.length]
        omega
      · simp [PotentialPaths.Walk.weight, ← hsumwt, add_assoc]
      · simp only [PotentialPaths.Walk.support, List.tail_cons]
        rw [support_eq_cons_tail q, hsup, support_eq_cons_tail q₁, List.cons_append]
        rfl

private theorem walk_len4_abs_weight_le {c : V → V → ℝ} {H : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hsw : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hlen : w.length = 4) (hsimple : GaugeAlternating.IsSimpleClosedWalk w) :
    |w.weight (GaugePaths.gaugeWeight c 0)| ≤ H := by
  cases w with
  | nil _ => simp [PotentialPaths.Walk.length] at hlen
  | @cons _ x₁ _ h01 q1 =>
    cases q1 with
    | nil _ => simp [PotentialPaths.Walk.length] at hlen
    | @cons _ x₂ _ h12 q2 =>
      cases q2 with
      | nil _ => simp [PotentialPaths.Walk.length] at hlen
      | @cons _ x₃ _ h23 q3 =>
        cases q3 with
        | nil _ => simp [PotentialPaths.Walk.length] at hlen
        | @cons _ x₄ _ h30 q4 =>
          cases q4 with
          | cons _ _ => simp [PotentialPaths.Walk.length] at hlen
          | nil _ =>
            rcases v with ⟨v0, b0⟩
            rcases x₁ with ⟨v1, b1⟩
            rcases x₂ with ⟨v2, b2⟩
            rcases x₃ with ⟨v3, b3⟩
            have hnd : ([(v1, b1), (v2, b2), (v3, b3), (v0, b0)] : List (V × Bool)).Nodup := by
              simpa [GaugeAlternating.IsSimpleClosedWalk, PotentialPaths.Walk.support] using hsimple
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or, List.nodup_nil, and_true] at hnd
            rcases hnd with ⟨⟨_, h13, _⟩, ⟨_, h20⟩, _⟩
            rcases h01 with ⟨hv01, hb01⟩
            rcases h12 with ⟨hv12, hb12⟩
            rcases h23 with ⟨hv23, hb23⟩
            rcases h30 with ⟨hv30, hb30⟩
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3
            all_goals
              try (exact False.elim (hb01 rfl))
              try (exact False.elim (hb12 rfl))
              try (exact False.elim (hb23 rfl))
              try (exact False.elim (hb30 rfl))
            · have hv02 : v0 ≠ v2 := fun h => h20 (Prod.ext h.symm rfl)
              have hv13 : v1 ≠ v3 := fun h => h13 (Prod.ext h rfl)
              have hdist : SwitchLower.PairwiseDistinct4 v0 v1 v3 v2 :=
                ⟨hv01, hv30.symm, hv02, hv13, hv12, hv23.symm⟩
              simp only [PotentialPaths.Walk.weight, GaugePaths.gaugeWeight]
              have hwt :
                  c v0 v1 + 0 + (-c v2 v1 + 0 + (c v2 v3 + 0 + (-c v0 v3 + 0 + 0))) =
                    SwitchLower.switchVal c v0 v1 v3 v2 := by
                simp only [SwitchLower.switchVal]
                rw [hc v2 v1 hv12.symm, hc v3 v2 hv23.symm]
                ring
              rw [hwt]
              exact hsw v0 v1 v3 v2 hdist
            · have hv02 : v0 ≠ v2 := fun h => h20 (Prod.ext h.symm rfl)
              have hv13 : v1 ≠ v3 := fun h => h13 (Prod.ext h rfl)
              have hdist : SwitchLower.PairwiseDistinct4 v0 v1 v3 v2 :=
                ⟨hv01, hv30.symm, hv02, hv13, hv12, hv23.symm⟩
              simp only [PotentialPaths.Walk.weight, GaugePaths.gaugeWeight]
              have hwt :
                  -c v1 v0 + 0 + (c v1 v2 + 0 + (-c v3 v2 + 0 + (c v3 v0 + 0 + 0))) =
                    -SwitchLower.switchVal c v0 v1 v3 v2 := by
                simp only [SwitchLower.switchVal]
                rw [hc v1 v0 hv01.symm, hc v3 v0 hv30]
                ring
              rw [hwt, abs_neg]
              exact hsw v0 v1 v3 v2 hdist

private theorem hex_weight_abs_le {c : V → V → ℝ} {H : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hH : 0 ≤ H)
    (hsw : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {v0 v1 v2 v3 v4 v5 : V}
    (hv01 : v0 ≠ v1) (hv12 : v1 ≠ v2) (hv23 : v2 ≠ v3)
    (hv34 : v3 ≠ v4) (hv45 : v4 ≠ v5) (hv50 : v5 ≠ v0)
    (hv02 : v0 ≠ v2) (hv04 : v0 ≠ v4) (hv24 : v2 ≠ v4)
    (hv13 : v1 ≠ v3) (hv15 : v1 ≠ v5) (hv35 : v3 ≠ v5) :
    |c v0 v1 - c v1 v2 + c v2 v3 - c v3 v4 + c v4 v5 - c v5 v0| ≤ 2 * H := by
  by_cases h03 : v0 ≠ v3
  · have hd1 : SwitchLower.PairwiseDistinct4 v0 v1 v3 v2 :=
      ⟨hv01, h03, hv02, hv13, hv12, hv23.symm⟩
    have hd2 : SwitchLower.PairwiseDistinct4 v4 v5 v3 v0 :=
      ⟨hv45, hv34.symm, hv04.symm, hv35.symm, hv50, h03.symm⟩
    have hsplit :
        c v0 v1 - c v1 v2 + c v2 v3 - c v3 v4 + c v4 v5 - c v5 v0 =
          SwitchLower.switchVal c v0 v1 v3 v2 + SwitchLower.switchVal c v4 v5 v3 v0 := by
      simp only [SwitchLower.switchVal]
      rw [hc v3 v2 hv23.symm, hc v3 v0 h03.symm, hc v4 v3 hv34.symm, hc v5 v0 hv50]
      ring
    rw [hsplit]
    calc
      |SwitchLower.switchVal c v0 v1 v3 v2 + SwitchLower.switchVal c v4 v5 v3 v0|
          ≤ |SwitchLower.switchVal c v0 v1 v3 v2| + |SwitchLower.switchVal c v4 v5 v3 v0| :=
            abs_add_le _ _
      _ ≤ H + H := add_le_add (hsw _ _ _ _ hd1) (hsw _ _ _ _ hd2)
      _ = 2 * H := by ring
  · by_cases h14 : v1 ≠ v4
    · have hd1 : SwitchLower.PairwiseDistinct4 v2 v3 v1 v4 :=
        ⟨hv23, hv12.symm, hv24, hv13.symm, hv34, h14⟩
      have hd2 : SwitchLower.PairwiseDistinct4 v0 v1 v5 v4 :=
        ⟨hv01, hv50.symm, hv04, hv15, h14, hv45.symm⟩
      have hsplit :
          c v0 v1 - c v1 v2 + c v2 v3 - c v3 v4 + c v4 v5 - c v5 v0 =
            SwitchLower.switchVal c v2 v3 v1 v4 + SwitchLower.switchVal c v0 v1 v5 v4 := by
        simp only [SwitchLower.switchVal]
        rw [hc v2 v1 hv12.symm, hc v5 v4 hv45.symm, hc v0 v5 hv50.symm]
        ring
      rw [hsplit]
      calc
        |SwitchLower.switchVal c v2 v3 v1 v4 + SwitchLower.switchVal c v0 v1 v5 v4|
            ≤ |SwitchLower.switchVal c v2 v3 v1 v4| + |SwitchLower.switchVal c v0 v1 v5 v4| :=
              abs_add_le _ _
        _ ≤ H + H := add_le_add (hsw _ _ _ _ hd1) (hsw _ _ _ _ hd2)
        _ = 2 * H := by ring
    · by_cases h25 : v2 ≠ v5
      · have hd1 : SwitchLower.PairwiseDistinct4 v0 v1 v5 v2 :=
          ⟨hv01, hv50.symm, hv02, hv15, hv12, h25.symm⟩
        have hd2 : SwitchLower.PairwiseDistinct4 v2 v3 v5 v4 :=
          ⟨hv23, h25, hv24, hv35, hv34, hv45.symm⟩
        have hsplit :
            c v0 v1 - c v1 v2 + c v2 v3 - c v3 v4 + c v4 v5 - c v5 v0 =
              SwitchLower.switchVal c v0 v1 v5 v2 + SwitchLower.switchVal c v2 v3 v5 v4 := by
          simp only [SwitchLower.switchVal]
          rw [hc v5 v2 h25.symm, hc v0 v5 hv50.symm, hc v5 v4 hv45.symm]
          ring
        rw [hsplit]
        calc
          |SwitchLower.switchVal c v0 v1 v5 v2 + SwitchLower.switchVal c v2 v3 v5 v4|
              ≤ |SwitchLower.switchVal c v0 v1 v5 v2| + |SwitchLower.switchVal c v2 v3 v5 v4| :=
                abs_add_le _ _
          _ ≤ H + H := add_le_add (hsw _ _ _ _ hd1) (hsw _ _ _ _ hd2)
          _ = 2 * H := by ring
      · push_neg at h03 h14 h25
        subst h03 h14 h25
        have hzero :
            c v0 v1 - c v1 v2 + c v2 v0 - c v0 v1 + c v1 v2 - c v2 v0 = 0 := by ring
        rw [hzero, abs_zero]
        linarith

private theorem walk_len6_abs_weight_le {c : V → V → ℝ} {H : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hH : 0 ≤ H)
    (hsw : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hlen : w.length = 6) (hsimple : GaugeAlternating.IsSimpleClosedWalk w) :
    |w.weight (GaugePaths.gaugeWeight c 0)| ≤ 2 * H := by
  cases w with
  | nil _ => simp [PotentialPaths.Walk.length] at hlen
  | @cons _ x₁ _ h01 q1 =>
    cases q1 with
    | nil _ => simp [PotentialPaths.Walk.length] at hlen
    | @cons _ x₂ _ h12 q2 =>
      cases q2 with
      | nil _ => simp [PotentialPaths.Walk.length] at hlen
      | @cons _ x₃ _ h23 q3 =>
        cases q3 with
        | nil _ => simp [PotentialPaths.Walk.length] at hlen
        | @cons _ x₄ _ h34 q4 =>
          cases q4 with
          | nil _ => simp [PotentialPaths.Walk.length] at hlen
          | @cons _ x₅ _ h45 q5 =>
            cases q5 with
            | nil _ => simp [PotentialPaths.Walk.length] at hlen
            | @cons _ x₆ _ h50 q6 =>
              cases q6 with
              | cons _ _ => simp [PotentialPaths.Walk.length] at hlen
              | nil _ =>
                rcases v with ⟨v0, b0⟩
                rcases x₁ with ⟨v1, b1⟩
                rcases x₂ with ⟨v2, b2⟩
                rcases x₃ with ⟨v3, b3⟩
                rcases x₄ with ⟨v4, b4⟩
                rcases x₅ with ⟨v5, b5⟩
                have hnd :
                    ([(v1, b1), (v2, b2), (v3, b3), (v4, b4), (v5, b5), (v0, b0)] :
                      List (V × Bool)).Nodup := by
                  simpa [GaugeAlternating.IsSimpleClosedWalk, PotentialPaths.Walk.support] using
                    hsimple
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                  not_or, List.nodup_nil, and_true] at hnd
                rcases hnd with ⟨⟨_, h13, _, h15, _⟩, ⟨_, h24, _, h20⟩, ⟨_, h35, _⟩, ⟨_, h40⟩, _⟩
                rcases h01 with ⟨hv01, hb01⟩
                rcases h12 with ⟨hv12, hb12⟩
                rcases h23 with ⟨hv23, hb23⟩
                rcases h34 with ⟨hv34, hb34⟩
                rcases h45 with ⟨hv45, hb45⟩
                rcases h50 with ⟨hv50, hb50⟩
                cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5
                all_goals
                  try (exact False.elim (hb01 rfl))
                  try (exact False.elim (hb12 rfl))
                  try (exact False.elim (hb23 rfl))
                  try (exact False.elim (hb34 rfl))
                  try (exact False.elim (hb45 rfl))
                  try (exact False.elim (hb50 rfl))
                · have hv02 : v0 ≠ v2 := fun h => h20 (Prod.ext h.symm rfl)
                  have hv04 : v0 ≠ v4 := fun h => h40 (Prod.ext h.symm rfl)
                  have hv24 : v2 ≠ v4 := fun h => h24 (Prod.ext h rfl)
                  have hv13 : v1 ≠ v3 := fun h => h13 (Prod.ext h rfl)
                  have hv15 : v1 ≠ v5 := fun h => h15 (Prod.ext h rfl)
                  have hv35 : v3 ≠ v5 := fun h => h35 (Prod.ext h rfl)
                  simp only [PotentialPaths.Walk.weight, GaugePaths.gaugeWeight]
                  have hwt :
                      c v0 v1 + 0 + (-c v2 v1 + 0 + (c v2 v3 + 0 +
                        (-c v4 v3 + 0 + (c v4 v5 + 0 + (-c v0 v5 + 0 + 0))))) =
                        c v0 v1 - c v1 v2 + c v2 v3 - c v3 v4 + c v4 v5 - c v5 v0 := by
                    rw [hc v2 v1 hv12.symm, hc v4 v3 hv34.symm, hc v0 v5 hv50.symm]
                    ring
                  rw [hwt]
                  exact hex_weight_abs_le hc hH hsw hv01 hv12 hv23 hv34 hv45 hv50
                    hv02 hv04 hv24 hv13 hv15 hv35
                · have hv02 : v0 ≠ v2 := fun h => h20 (Prod.ext h.symm rfl)
                  have hv04 : v0 ≠ v4 := fun h => h40 (Prod.ext h.symm rfl)
                  have hv24 : v2 ≠ v4 := fun h => h24 (Prod.ext h rfl)
                  have hv13 : v1 ≠ v3 := fun h => h13 (Prod.ext h rfl)
                  have hv15 : v1 ≠ v5 := fun h => h15 (Prod.ext h rfl)
                  have hv35 : v3 ≠ v5 := fun h => h35 (Prod.ext h rfl)
                  simp only [PotentialPaths.Walk.weight, GaugePaths.gaugeWeight]
                  have hwt :
                      -c v1 v0 + 0 + (c v1 v2 + 0 + (-c v3 v2 + 0 +
                        (c v3 v4 + 0 + (-c v5 v4 + 0 + (c v5 v0 + 0 + 0))))) =
                        -(c v0 v1 - c v1 v2 + c v2 v3 - c v3 v4 + c v4 v5 - c v5 v0) := by
                    rw [hc v1 v0 hv01.symm, hc v3 v2 hv23.symm, hc v5 v4 hv45.symm]
                    ring
                  rw [hwt, abs_neg]
                  exact hex_weight_abs_le hc hH hsw hv01 hv12 hv23 hv34 hv45 hv50
                    hv02 hv04 hv24 hv13 hv15 hv35

private theorem split_chord_pair (c : V → V → ℝ) {v x : V × Bool}
    (p₁ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v x)
    (p₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) x v)
    (h1pos : 1 ≤ p₁.length) (h2pos : 1 ≤ p₂.length)
    (hnd : (p₁.support.tail ++ p₂.support.tail).Nodup)
    (hchord : GaugePaths.gaugeAdj v x) :
    ∃ (w₁ w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      w₁.length = p₁.length + 1 ∧
      w₂.length = p₂.length + 1 ∧
      GaugeAlternating.IsSimpleClosedWalk w₁ ∧
      GaugeAlternating.IsSimpleClosedWalk w₂ ∧
      w₁.weight (GaugePaths.gaugeWeight c 0) + w₂.weight (GaugePaths.gaugeWeight c 0) =
        p₁.weight (GaugePaths.gaugeWeight c 0) + p₂.weight (GaugePaths.gaugeWeight c 0) := by
  have hnd_parts := List.nodup_append.mp hnd
  let w₁ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v :=
    p₁.snoc (GaugeAlternating.gaugeAdj_symm hchord)
  let w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v :=
    .cons hchord p₂
  refine ⟨w₁, w₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w₁, PotentialPaths.Walk.snoc_length]
  · simp [w₂, PotentialPaths.Walk.length]
  · unfold GaugeAlternating.IsSimpleClosedWalk
    rw [snoc_support_tail, List.nodup_append]
    refine ⟨hnd_parts.1, List.nodup_singleton v, ?_⟩
    intro a ha hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hnd_parts.2.2 ha (end_mem_support_tail p₂ h2pos)
  · unfold GaugeAlternating.IsSimpleClosedWalk
    have hsup2 : w₂.support.tail = x :: p₂.support.tail := by
      simp only [w₂, PotentialPaths.Walk.support, List.tail_cons]
      exact support_eq_cons_tail p₂
    rw [hsup2, List.nodup_cons]
    refine ⟨?_, hnd_parts.2.1⟩
    intro hxmem
    exact hnd_parts.2.2 (end_mem_support_tail p₁ h1pos) hxmem
  · simp only [w₁, w₂, PotentialPaths.Walk.snoc_weight, PotentialPaths.Walk.weight]
    rw [GaugeAlternating.gaugeWeight_zero_symm c hchord]
    ring

private theorem simple_closed_walk_chord_split (c : V → V → ℝ) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hlen : 8 ≤ w.length) (hsimple : GaugeAlternating.IsSimpleClosedWalk w) :
    ∃ (w₁ w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      4 ≤ w₁.length ∧ 4 ≤ w₂.length ∧
      w₁.length < w.length ∧ w₂.length < w.length ∧
      w₁.length + w₂.length = w.length + 2 ∧
      GaugeAlternating.IsSimpleClosedWalk w₁ ∧
      GaugeAlternating.IsSimpleClosedWalk w₂ ∧
      w₁.weight (GaugePaths.gaugeWeight c 0) + w₂.weight (GaugePaths.gaugeWeight c 0) =
        w.weight (GaugePaths.gaugeWeight c 0) := by
  rcases walk_split_at_prefix (GaugePaths.gaugeWeight c 0) w 3 (by omega) with
    ⟨x₃, p₃, q₃, hp3len, hlen3, hwt3, hsup3⟩
  rcases walk_split_at_prefix (GaugePaths.gaugeWeight c 0) q₃ 2 (by omega) with
    ⟨x₅, p₃₅, q₅, hp35len, hlen5, hwt5, hsup5⟩
  have hnd3 : (p₃.support.tail ++ q₃.support.tail).Nodup := by
    rw [← hsup3]
    exact hsimple
  have hnd35 : (p₃.support.tail ++ (p₃₅.support.tail ++ q₅.support.tail)).Nodup := by
    rw [← hsup5]
    exact hnd3
  have hx3_snd : v.2 ≠ x₃.2 := by
    intro heq
    have hev : Even p₃.length := (GaugeAlternating.walk_even_length_iff_snd_eq p₃).mpr heq
    rw [hp3len] at hev
    exact (by decide : ¬ Even 3) hev
  have hx35_snd : x₃.2 = x₅.2 :=
    (GaugeAlternating.walk_even_length_iff_snd_eq p₃₅).mp (by rw [hp35len]; exact ⟨1, rfl⟩)
  have hx5_snd : v.2 ≠ x₅.2 := by rwa [← hx35_snd]
  have hx35_ne : x₃ ≠ x₅ := by
    intro heq
    have hdisj := (List.nodup_append.mp hnd35).2.2
    have hm1 : x₃ ∈ p₃.support.tail := end_mem_support_tail p₃ (by omega)
    have hm2 : x₅ ∈ p₃₅.support.tail ++ q₅.support.tail :=
      List.mem_append_left _ (end_mem_support_tail p₃₅ (by omega))
    have hmem_eq : ∀ {l : List (V × Bool)} {a b : V × Bool}, a = b → b ∈ l → a ∈ l := by
      intro l a b h hb
      subst h
      exact hb
    exact hdisj hm1 (hmem_eq heq hm2)
  have hx35_fst : x₃.1 ≠ x₅.1 := by
    intro heq
    exact hx35_ne (Prod.ext heq hx35_snd)
  by_cases h03 : v.1 ≠ x₃.1
  · have hchord : GaugePaths.gaugeAdj v x₃ := ⟨h03, hx3_snd⟩
    rcases split_chord_pair c p₃ q₃ (by omega) (by omega) hnd3 hchord with
      ⟨w₁, w₂, hw1len, hw2len, hw1s, hw2s, hwwt⟩
    exact ⟨w₁, w₂, by omega, by omega, by omega, by omega, by omega, hw1s, hw2s,
      hwwt.trans hwt3⟩
  · push_neg at h03
    have h05 : v.1 ≠ x₅.1 := by rwa [h03]
    have hchord : GaugePaths.gaugeAdj v x₅ := ⟨h05, hx5_snd⟩
    let p₅ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v x₅ := p₃.append p₃₅
    have hp5len : p₅.length = 5 := by
      simp [p₅, PotentialPaths.Walk.append_length, hp3len, hp35len]
    have hp5wt :
        p₅.weight (GaugePaths.gaugeWeight c 0) + q₅.weight (GaugePaths.gaugeWeight c 0) =
          w.weight (GaugePaths.gaugeWeight c 0) := by
      rw [PotentialPaths.Walk.append_weight, add_assoc, hwt5, hwt3]
    have hnd5 : (p₅.support.tail ++ q₅.support.tail).Nodup := by
      simpa [p₅, append_support_tail, List.append_assoc] using hnd35
    rcases split_chord_pair c p₅ q₅ (by omega) (by omega) hnd5 hchord with
      ⟨w₁, w₂, hw1len, hw2len, hw1s, hw2s, hwwt⟩
    exact ⟨w₁, w₂, by omega, by omega, by omega, by omega, by omega, hw1s, hw2s,
      hwwt.trans hp5wt⟩

private theorem simple_closed_walk_abs_weight_le_aux {c : V → V → ℝ} {H : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hH : 0 ≤ H)
    (hsw : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H) :
    ∀ (n : ℕ) {v : V × Bool}
      (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      w.length ≤ n → 2 ≤ w.length → GaugeAlternating.IsSimpleClosedWalk w →
      |w.weight (GaugePaths.gaugeWeight c 0)| ≤ ((w.length : ℝ) / 2 - 1) * H
  | 0, _, w, hle, h2, _ => by omega
  | n + 1, v, w, hle, h2, hsimple => by
    rcases GaugeAlternating.closed_walk_even_length w with ⟨m, hm⟩
    have hcases : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 ∨ 8 ≤ w.length := by omega
    rcases hcases with hlen2 | hlen4 | hlen6 | hlen8
    · rw [GaugeAlternating.closed_walk_length_two_base_weight c w hlen2, hlen2, abs_zero]
      norm_num
    · rw [hlen4]
      have h := walk_len4_abs_weight_le hc hsw w hlen4 hsimple
      norm_num
      exact h
    · rw [hlen6]
      have h := walk_len6_abs_weight_le hc hH hsw w hlen6 hsimple
      norm_num
      exact h
    · rcases simple_closed_walk_chord_split c w hlen8 hsimple with
        ⟨w₁, w₂, hw1_4, hw2_4, hw1_lt, hw2_lt, hsumlen, hw1s, hw2s, hsumwt⟩
      have ih1 := simple_closed_walk_abs_weight_le_aux hc hH hsw n w₁
        (by omega) (by omega) hw1s
      have ih2 := simple_closed_walk_abs_weight_le_aux hc hH hsw n w₂
        (by omega) (by omega) hw2s
      have hcast : (w₁.length : ℝ) + (w₂.length : ℝ) = (w.length : ℝ) + 2 := by
        exact_mod_cast hsumlen
      rw [← hsumwt]
      calc
        |w₁.weight (GaugePaths.gaugeWeight c 0) + w₂.weight (GaugePaths.gaugeWeight c 0)|
            ≤ |w₁.weight (GaugePaths.gaugeWeight c 0)| +
              |w₂.weight (GaugePaths.gaugeWeight c 0)| := abs_add_le _ _
        _ ≤ ((w₁.length : ℝ) / 2 - 1) * H + ((w₂.length : ℝ) / 2 - 1) * H :=
            add_le_add ih1 ih2
        _ = ((w.length : ℝ) / 2 - 1) * H := by
            have hlin : ((w₁.length : ℝ) / 2 - 1) + ((w₂.length : ℝ) / 2 - 1) =
                (w.length : ℝ) / 2 - 1 := by linarith
            calc
              ((w₁.length : ℝ) / 2 - 1) * H + ((w₂.length : ℝ) / 2 - 1) * H
                  = (((w₁.length : ℝ) / 2 - 1) + ((w₂.length : ℝ) / 2 - 1)) * H := by ring
              _ = ((w.length : ℝ) / 2 - 1) * H := by rw [hlin]

/-- Each simple closed walk of length `L ≥ 2` has absolute base weight less than or equal to `(L / 2 - 1) * H`. -/
theorem simple_closed_walk_abs_weight_le {c : V → V → ℝ} {H : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hH : 0 ≤ H)
    (hsw : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (h2 : 2 ≤ w.length) (hsimple : GaugeAlternating.IsSimpleClosedWalk w) :
    |w.weight (GaugePaths.gaugeWeight c 0)| ≤ ((w.length : ℝ) / 2 - 1) * H :=
  simple_closed_walk_abs_weight_le_aux hc hH hsw w.length w le_rfl h2 hsimple

end WalkSwitchBound

section UpperTheorem

variable {V : Type*}

/-- A symmetric table with switch bound `H` has a potential with error at most `H * (n - 3) / (2 * n - 4)` for `n ≥ 4`. -/
theorem exists_potential_of_switch_bound [Fintype V]
    {c : V → V → ℝ} {H : ℝ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hH : 0 ≤ H)
    (hcard : 4 ≤ Fintype.card V)
    (hsw : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H) :
    ∃ p : V → ℝ, ∀ i j : V, i ≠ j →
      |c i j - p i - p j| ≤
        H * ((Fintype.card V : ℝ) - 3) / (2 * (Fintype.card V : ℝ) - 4) := by
  let nR : ℝ := (Fintype.card V : ℝ)
  let ε : ℝ := H * (nR - 3) / (2 * nR - 4)
  change ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε
  rw [gauge_exists_real_iff_no_short_simple_negative_walk_symm hc hcard]
  rintro ⟨v, w, hw2, hwlen, _, hwsimple, _, hwneg⟩
  have habs := simple_closed_walk_abs_weight_le hc hH hsw w hw2 hwsimple
  have hlow : -(((w.length : ℝ) / 2 - 1) * H) ≤ w.weight (GaugePaths.gaugeWeight c 0) :=
    (abs_le.mp habs).1
  have hn4 : (4 : ℝ) ≤ nR := by
    dsimp only [nR]
    exact_mod_cast hcard
  have hden : 0 < 2 * nR - 4 := by linarith
  have hwlenR : (w.length : ℝ) ≤ 2 * nR - 4 := by
    have hnat : w.length + 4 ≤ 2 * Fintype.card V := by omega
    have hcast : (w.length : ℝ) + 4 ≤ 2 * nR := by
      dsimp only [nR]
      exact_mod_cast hnat
    linarith
  have hmul :
      (2 * nR - 4) * (((w.length : ℝ) / 2 - 1) * H) ≤
        (2 * nR - 4) * ((w.length : ℝ) * ε) := by
    have hrhs : (2 * nR - 4) * ((w.length : ℝ) * ε) = (w.length : ℝ) * (H * (nR - 3)) := by
      dsimp only [ε]
      field_simp [ne_of_gt hden]
    rw [hrhs]
    have hdiff :
        (w.length : ℝ) * (H * (nR - 3)) - (2 * nR - 4) * (((w.length : ℝ) / 2 - 1) * H) =
          ((2 * nR - 4) - (w.length : ℝ)) * H := by ring
    have hnonneg : 0 ≤ ((2 * nR - 4) - (w.length : ℝ)) * H :=
      mul_nonneg (by linarith) hH
    linarith
  have hbound : ((w.length : ℝ) / 2 - 1) * H ≤ (w.length : ℝ) * ε :=
    le_of_mul_le_mul_left hmul hden
  rw [GaugeRadius.walk_weight_gaugeWeight] at hwneg
  linarith

/-- For each symmetric rational table on `n ≥ 4` vertices with switch bound `H ≥ 0`, the optimal radius is less than or equal to `H * (n - 3) / (2 * n - 4)`. -/
theorem optimalRadius_le_of_switch_bound [Fintype V] [DecidableEq V]
    {c : V → V → ℚ} {H : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hH : 0 ≤ H)
    (hcard : 4 ≤ Fintype.card V)
    (hsw : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal (fun i j => (c i j : ℝ)) u v x y| ≤ (H : ℝ)) :
    GaugeRadius.optimalRadius c ≤
      H * ((Fintype.card V : ℚ) - 3) / (2 * (Fintype.card V : ℚ) - 4) := by
  let ε : ℚ := H * ((Fintype.card V : ℚ) - 3) / (2 * (Fintype.card V : ℚ) - 4)
  have hcR : ∀ i j : V, i ≠ j → (c i j : ℝ) = (c j i : ℝ) := fun i j hij => by
    exact_mod_cast hc i j hij
  have hHR : (0 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hε0 : 0 ≤ ε := by
    have hn4 : (4 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
    dsimp only [ε]
    exact div_nonneg (mul_nonneg hH (by linarith)) (by linarith)
  have hεR : (ε : ℝ) = (H : ℝ) * ((Fintype.card V : ℝ) - 3) / (2 * (Fintype.card V : ℝ) - 4) := by
    dsimp only [ε]
    push_cast
    rfl
  obtain ⟨p, hp⟩ := exists_potential_of_switch_bound hcR hHR hcard hsw
  have hreal_int :
      ∃ p : V → ℝ, ∀ i j : V, i ≠ j →
        (((c i j - ε : ℚ) : ℝ) ≤ p i + p j ∧ p i + p j ≤ ((c i j + ε : ℚ) : ℝ)) := by
    refine ⟨p, fun i j hij => ?_⟩
    have h := abs_le.mp (hp i j hij)
    rw [← hεR] at h
    push_cast
    constructor <;> linarith
  have hl : ∀ i j : V, i ≠ j → c i j - ε = c j i - ε := fun i j hij => by rw [hc i j hij]
  have hu : ∀ i j : V, i ≠ j → c i j + ε = c j i + ε := fun i j hij => by rw [hc i j hij]
  obtain ⟨q, hq⟩ := (GaugeIntervals.exists_rat_iff_exists_real hl hu).mpr hreal_int
  have hq_abs : ∀ i j : V, i ≠ j → |c i j - q i - q j| ≤ ε := by
    intro i j hij
    have h := hq i j hij
    rw [abs_le]
    constructor <;> linarith
  exact (GaugeRadius.exists_rat_iff_optimalRadius_le hc hε0).mp ⟨q, hq_abs⟩

end UpperTheorem

section Sharpness

/-- Symmetric parity-maximum table on `Fin n` with factor `H`. -/
def parityMaxCost (n : ℕ) (H : ℝ) (i j : Fin n) : ℝ :=
  if Even (max i.val j.val) then H else 0

/-- Rational parity-maximum table on `Fin n` with unit weight. -/
def parityMaxCostQ (n : ℕ) (i j : Fin n) : ℚ :=
  if Even (max i.val j.val) then 1 else 0

/-- The parity-maximum table is symmetric. -/
theorem parityMaxCost_symm (n : ℕ) (H : ℝ) (i j : Fin n) :
    parityMaxCost n H i j = parityMaxCost n H j i := by
  simp [parityMaxCost, max_comm]

/-- The rational parity-maximum table is symmetric. -/
theorem parityMaxCostQ_symm (n : ℕ) (i j : Fin n) :
    parityMaxCostQ n i j = parityMaxCostQ n j i := by
  simp [parityMaxCostQ, max_comm]

/-- Each four-vertex switch of `parityMaxCost n H` has absolute value less than or equal to `H`. -/
theorem parityMaxCost_switch_le {n : ℕ} {H : ℝ} (hH : 0 ≤ H) (u v x y : Fin n) :
    |SwitchLower.switchVal (parityMaxCost n H) u v x y| ≤ H := by
  let g : ℕ → ℝ := fun k => if Even k then H else 0
  have hg_bounds : ∀ k : ℕ, 0 ≤ g k ∧ g k ≤ H := by
    intro k
    dsimp only [g]
    split_ifs
    · exact ⟨hH, le_rfl⟩
    · exact ⟨le_rfl, hH⟩
  have hdiff : ∀ a b : ℕ, |g a - g b| ≤ H := by
    intro a b
    have ha := hg_bounds a
    have hb := hg_bounds b
    rw [abs_le]
    constructor <;> linarith
  have hsw_eq :
      SwitchLower.switchVal (parityMaxCost n H) u v x y =
        g (max u.val v.val) + g (max x.val y.val) -
          g (max u.val x.val) - g (max v.val y.val) := rfl
  rw [hsw_eq]
  have hcases :
      (v.val ≤ u.val ∧ x.val ≤ u.val ∧ y.val ≤ u.val) ∨
      (u.val ≤ v.val ∧ x.val ≤ v.val ∧ y.val ≤ v.val) ∨
      (u.val ≤ x.val ∧ v.val ≤ x.val ∧ y.val ≤ x.val) ∨
      (u.val ≤ y.val ∧ v.val ≤ y.val ∧ x.val ≤ y.val) := by omega
  rcases hcases with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩
  · rw [max_eq_left h1, max_eq_left h2]
    have hcancel :
        g u.val + g (max x.val y.val) - g u.val - g (max v.val y.val) =
          g (max x.val y.val) - g (max v.val y.val) := by ring
    rw [hcancel]
    exact hdiff _ _
  · rw [max_eq_right h1, max_eq_left h3]
    have hcancel :
        g v.val + g (max x.val y.val) - g (max u.val x.val) - g v.val =
          g (max x.val y.val) - g (max u.val x.val) := by ring
    rw [hcancel]
    exact hdiff _ _
  · rw [max_eq_left h3, max_eq_right h1]
    have hcancel :
        g (max u.val v.val) + g x.val - g x.val - g (max v.val y.val) =
          g (max u.val v.val) - g (max v.val y.val) := by ring
    rw [hcancel]
    exact hdiff _ _
  · rw [max_eq_right h3, max_eq_right h2]
    have hcancel :
        g (max u.val v.val) + g y.val - g (max u.val x.val) - g y.val =
          g (max u.val v.val) - g (max u.val x.val) := by ring
    rw [hcancel]
    exact hdiff _ _

/-- For `n ≥ 4` and `H ≥ 0`, `parityMaxCost n H` reaches switch imbalance `H` on four pairwise different vertices. -/
theorem parityMaxCost_exists_switch_eq {n : ℕ} (hn : 4 ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    ∃ u v x y : Fin n, SwitchLower.PairwiseDistinct4 u v x y ∧
      |SwitchLower.switchVal (parityMaxCost n H) u v x y| = H := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  refine ⟨v0, v1, v2, v3, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; have hv := congrArg Fin.val h; simp [v0, v1, v2, v3] at hv)
  · have hval : SwitchLower.switchVal (parityMaxCost n H) v0 v1 v2 v3 = -H := by
      have he1 : ¬ Even 1 := by decide
      have he2 : Even 2 := by decide
      have he3 : ¬ Even 3 := by decide
      simp [SwitchLower.switchVal, parityMaxCost, v0, v1, v2, v3, he1, he2, he3]
    rw [hval, abs_neg, abs_of_nonneg hH]

private def castWalk {U : Type*} {adj : U → U → Prop} {u₁ v₁ u₂ v₂ : U}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : PotentialPaths.Walk adj u₁ v₁) :
    PotentialPaths.Walk adj u₂ v₂ := by
  subst hu
  subst hv
  exact p

private theorem castWalk_length {U : Type*} {adj : U → U → Prop} {u₁ v₁ u₂ v₂ : U}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : PotentialPaths.Walk adj u₁ v₁) :
    (castWalk hu hv p).length = p.length := by
  subst hu
  subst hv
  rfl

private theorem castWalk_weight {U : Type*} {adj : U → U → Prop} {α : Type*} [AddMonoid α]
    (wt : U → U → α) {u₁ v₁ u₂ v₂ : U}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : PotentialPaths.Walk adj u₁ v₁) :
    (castWalk hu hv p).weight wt = p.weight wt := by
  subst hu
  subst hv
  rfl

private theorem castWalk_support {U : Type*} {adj : U → U → Prop} {u₁ v₁ u₂ v₂ : U}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : PotentialPaths.Walk adj u₁ v₁) :
    (castWalk hu hv p).support = p.support := by
  subst hu
  subst hv
  rfl

private def switchBridgeFwd (n : ℕ) (hn : 5 ≤ n) :
    ∀ (k : ℕ) (_hk : k ≤ n - 5),
      PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n))
        ((⟨2, by omega⟩ : Fin n), true) ((⟨2 + k, by omega⟩ : Fin n), decide (Even k))
  | 0, _ => .nil ((⟨2, by omega⟩ : Fin n), true)
  | k + 1, hk =>
    (switchBridgeFwd n hn k (by omega)).snoc
      (show GaugePaths.gaugeAdj (V := Fin n)
          ((⟨2 + k, by omega⟩ : Fin n), decide (Even k))
          ((⟨2 + (k + 1), by omega⟩ : Fin n), decide (Even (k + 1))) from
        ⟨by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega,
         by
          simp only [Nat.even_add_one]
          by_cases he : Even k <;> simp [he]⟩)

private theorem switchBridgeFwd_length (n : ℕ) (hn : 5 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n - 5), (switchBridgeFwd n hn k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [switchBridgeFwd, PotentialPaths.Walk.snoc_length, switchBridgeFwd_length n hn k (by omega)]

private theorem switchBridgeFwd_weight (n : ℕ) (hn : 5 ≤ n) (H : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n - 5),
      (switchBridgeFwd n hn k hk).weight
        (GaugePaths.gaugeWeight (parityMaxCost n H) 0) = ((k / 2 : ℕ) : ℝ) * H
  | 0, _ => by simp [switchBridgeFwd, PotentialPaths.Walk.weight]
  | k + 1, hk => by
    rw [switchBridgeFwd, PotentialPaths.Walk.snoc_weight,
      switchBridgeFwd_weight n hn H k (by omega)]
    have hmax : max (2 + k) (2 + (k + 1)) = 2 + k + 1 := by omega
    have hmax' : max (2 + (k + 1)) (2 + k) = 2 + k + 1 := by omega
    by_cases he : Even k
    · have hne : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      have hne2 : ¬ Even (2 + k + 1) := by
        rcases he with ⟨m, rfl⟩
        intro ⟨r, hr⟩
        omega
      have hdiv : (k + 1) / 2 = k / 2 := by
        rcases he with ⟨m, rfl⟩
        omega
      simp only [GaugePaths.gaugeWeight, parityMaxCost, he, hne, decide_true, decide_false,
        hmax', hne2, ↓reduceIte, neg_zero, add_zero, hdiv]
    · have he1 : Even (k + 1) := by rwa [Nat.even_add_one]
      have he2 : Even (2 + k + 1) := by
        rcases he1 with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by
        rcases he1 with ⟨m, hm⟩
        omega
      simp only [GaugePaths.gaugeWeight, parityMaxCost, he, he1, decide_false, decide_true,
        hmax, he2, ↓reduceIte, add_zero, hdiv]
      push_cast
      ring

private theorem switchBridgeFwd_support_tail_nodup (n : ℕ) (hn : 5 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n - 5),
      (switchBridgeFwd n hn k hk).support.tail.Nodup ∧
      ∀ x ∈ (switchBridgeFwd n hn k hk).support.tail,
        3 ≤ x.1.val ∧ x.1.val ≤ 2 + k ∧ x.2 = decide (Even (x.1.val - 2))
  | 0, _ => by
    simp [switchBridgeFwd, PotentialPaths.Walk.support]
  | k + 1, hk => by
    rcases switchBridgeFwd_support_tail_nodup n hn k (by omega) with ⟨hnd, hmem⟩
    rw [switchBridgeFwd, snoc_support_tail]
    constructor
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro a ha hb
      simp only [List.mem_singleton] at hb
      subst hb
      have ha_bd := (hmem _ ha).2.1
      dsimp only at ha_bd
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · rcases hmem x hx1 with ⟨h3, hle, hsnd⟩
        exact ⟨h3, by omega, hsnd⟩
      · simp only [List.mem_singleton] at hx2
        subst hx2
        refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
        have hsub : 2 + (k + 1) - 2 = k + 1 := by omega
        simp [hsub]

private theorem flipReverse_support {U : Type*} {u v : U × Bool}
    (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := U)) u v) :
    (GaugeAlternating.flipReverse p).support =
      p.support.reverse.map GaugeAlternating.flipVertex := by
  induction p with
  | nil _ => rfl
  | cons _ q ih =>
    have hsnoc :
        ∀ {x y z : U × Bool} (r : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := U)) x y)
          (e : GaugePaths.gaugeAdj y z),
          (r.snoc e).support = r.support ++ [z] := by
      intro x y z r e
      induction r with
      | nil _ => rfl
      | cons _ r' ihr =>
        simp [PotentialPaths.Walk.snoc, PotentialPaths.Walk.append,
          PotentialPaths.Walk.support] at ihr ⊢
        exact ihr e
    rw [GaugeAlternating.flipReverse, hsnoc, ih, PotentialPaths.Walk.support,
      List.reverse_cons, List.map_append]
    rfl

private theorem flipVertex_inj {U : Type*} :
    Function.Injective (GaugeAlternating.flipVertex (V := U)) := by
  intro x y h
  have := congrArg GaugeAlternating.flipVertex h
  simpa [GaugeAlternating.flipVertex_flipVertex] using this

/-- For each `n ≥ 4` and `H ≥ 0`, `parityMaxCost n H` has a simple closed walk of length `2 * n - 4` and absolute weight `(n - 3) * H`. -/
theorem parityMaxCost_exists_barbell_walk {n : ℕ} (hn : 4 ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    ∃ (v : Fin n × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) v v),
      w.length = 2 * n - 4 ∧
      GaugeAlternating.IsSimpleClosedWalk w ∧
      |w.weight (GaugePaths.gaugeWeight (parityMaxCost n H) 0)| = ((n : ℝ) - 3) * H := by
  by_cases hn4 : n = 4
  · subst hn4
    let v0 : Fin 4 := ⟨0, by omega⟩
    let v1 : Fin 4 := ⟨1, by omega⟩
    let v2 : Fin 4 := ⟨2, by omega⟩
    let v3 : Fin 4 := ⟨3, by omega⟩
    let w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin 4)) (v0, false) (v0, false) :=
      .cons (GaugePaths.gaugeAdj_false_true (i := v0) (j := v1) (by decide))
        (.cons (GaugePaths.gaugeAdj_true_false (i := v2) (j := v1) (by decide))
          (.cons (GaugePaths.gaugeAdj_false_true (i := v2) (j := v3) (by decide))
            (.cons (GaugePaths.gaugeAdj_true_false (i := v0) (j := v3) (by decide))
              (.nil (v0, false)))))
    refine ⟨(v0, false), w, rfl, ?_, ?_⟩
    · simp only [GaugeAlternating.IsSimpleClosedWalk, w, PotentialPaths.Walk.support,
        List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      decide
    · have he1 : ¬ Even 1 := by decide
      have he2 : Even 2 := by decide
      have he3 : ¬ Even 3 := by decide
      have hwt : w.weight (GaugePaths.gaugeWeight (parityMaxCost 4 H) 0) = -H := by
        simp [w, PotentialPaths.Walk.weight, GaugePaths.gaugeWeight, parityMaxCost,
          v0, v1, v2, v3, he1, he2, he3]
      rw [hwt, abs_neg, abs_of_nonneg hH]
      norm_num
  · have hn5 : 5 ≤ n := by omega
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let va : Fin n := ⟨n - 3, by omega⟩
    let vb : Fin n := ⟨n - 2, by omega⟩
    let vc : Fin n := ⟨n - 1, by omega⟩
    let bend : Bool := decide (Even (n - 5))
    let pTri1 : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (v2, false) (v2, true) :=
      .cons (GaugePaths.gaugeAdj_false_true (i := v2) (j := v0) (by simp [v2, v0]))
        (.cons (GaugePaths.gaugeAdj_true_false (i := v1) (j := v0) (by simp [v1, v0]))
          (.cons (GaugePaths.gaugeAdj_false_true (i := v1) (j := v2) (by simp [v1, v2]))
            (.nil (v2, true))))
    have hidx_a : (⟨2 + (n - 5), by omega⟩ : Fin n) = va := Fin.ext (by simp [va]; omega)
    let pFwd : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (v2, true) (va, bend) :=
      castWalk (u₁ := (⟨2, by omega⟩, true))
        (v₁ := (⟨2 + (n - 5), by omega⟩, decide (Even (n - 5))))
        rfl (Prod.ext hidx_a rfl) (switchBridgeFwd n hn5 (n - 5) le_rfl)
    let pTri2 : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (va, bend) (va, !bend) :=
      .cons (show GaugePaths.gaugeAdj (V := Fin n) (va, bend) (vb, !bend) from
          ⟨by intro h; have hv := congrArg Fin.val h; simp [va, vb] at hv; omega,
           by cases bend <;> simp⟩)
        (.cons (show GaugePaths.gaugeAdj (V := Fin n) (vb, !bend) (vc, bend) from
            ⟨by intro h; have hv := congrArg Fin.val h; simp [vb, vc] at hv; omega,
             by cases bend <;> simp⟩)
          (.cons (show GaugePaths.gaugeAdj (V := Fin n) (vc, bend) (va, !bend) from
              ⟨by intro h; have hv := congrArg Fin.val h; simp [vc, va] at hv; omega,
               by cases bend <;> simp⟩)
            (.nil (va, !bend))))
    let pBack : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (va, !bend) (v2, false) :=
      castWalk rfl rfl (GaugeAlternating.flipReverse pFwd)
    let w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (v2, false) (v2, false) :=
      pTri1.append (pFwd.append (pTri2.append pBack))
    have hp1len : pTri1.length = 3 := rfl
    have hp2len : pFwd.length = n - 5 := by
      simp [pFwd, castWalk_length, switchBridgeFwd_length]
    have hp3len : pTri2.length = 3 := rfl
    have hp4len : pBack.length = n - 5 := by
      simp [pBack, castWalk_length, GaugeAlternating.flipReverse_length, hp2len]
    have hw_len : w.length = 2 * n - 4 := by
      have htot : w.length = pTri1.length + (pFwd.length + (pTri2.length + pBack.length)) := by
        simp [w, PotentialPaths.Walk.append_length]
      omega
    have hp1_wt : pTri1.weight (GaugePaths.gaugeWeight (parityMaxCost n H) 0) = 2 * H := by
      have he1 : ¬ Even 1 := by decide
      have he2 : Even 2 := by decide
      simp [pTri1, PotentialPaths.Walk.weight, GaugePaths.gaugeWeight, parityMaxCost,
        v0, v1, v2, he1, he2]
      ring
    have hp2_wt : pFwd.weight (GaugePaths.gaugeWeight (parityMaxCost n H) 0) =
        (((n - 5) / 2 : ℕ) : ℝ) * H := by
      simp [pFwd, castWalk_weight, switchBridgeFwd_weight]
    have hp3_wt : pTri2.weight (GaugePaths.gaugeWeight (parityMaxCost n H) 0) =
        if Even (n - 5) then 0 else H := by
      have hmax_ab : max (n - 3) (n - 2) = n - 2 := max_eq_right (by omega)
      have hmax_ba : max (n - 2) (n - 3) = n - 2 := max_eq_left (by omega)
      have hmax_bc : max (n - 2) (n - 1) = n - 1 := max_eq_right (by omega)
      have hmax_cb : max (n - 1) (n - 2) = n - 1 := max_eq_left (by omega)
      have hmax_ca : max (n - 1) (n - 3) = n - 1 := max_eq_left (by omega)
      have hmax_ac : max (n - 3) (n - 1) = n - 1 := max_eq_right (by omega)
      by_cases he : Even (n - 5)
      · have hne2 : ¬ Even (n - 2) := by
          rcases he with ⟨m, hm⟩
          intro ⟨r, hr⟩
          omega
        have hbend : bend = true := by simp [bend, he]
        simp only [pTri2, PotentialPaths.Walk.weight, hbend, Bool.not_true,
          GaugePaths.gaugeWeight, parityMaxCost, va, vb, vc,
          hmax_ab, hmax_ba, hmax_bc, hmax_cb, hmax_ca, hmax_ac,
          he, hne2, ↓reduceIte]
        ring
      · have he2 : Even (n - 2) := by
          have hodd : Odd (n - 5) := Nat.not_even_iff_odd.mp he
          rcases hodd with ⟨m, hm⟩
          exact ⟨m + 2, by omega⟩
        have hbend : bend = false := by simp [bend, he]
        simp only [pTri2, PotentialPaths.Walk.weight, hbend, Bool.not_false,
          GaugePaths.gaugeWeight, parityMaxCost, va, vb, vc,
          hmax_ab, hmax_ba, hmax_bc, hmax_cb, hmax_ca, hmax_ac,
          he, he2, ↓reduceIte]
        ring
    have hp4_wt : pBack.weight (GaugePaths.gaugeWeight (parityMaxCost n H) 0) =
        (((n - 5) / 2 : ℕ) : ℝ) * H := by
      rw [castWalk_weight,
        GaugeAlternating.flipReverse_weight _
          (GaugeAlternating.gaugeWeight_flipVertex_symm 0 (fun i j _ => parityMaxCost_symm n H i j)),
        hp2_wt]
    have hw_wt : w.weight (GaugePaths.gaugeWeight (parityMaxCost n H) 0) = ((n : ℝ) - 3) * H := by
      rw [show w = pTri1.append (pFwd.append (pTri2.append pBack)) from rfl,
        PotentialPaths.Walk.append_weight, PotentialPaths.Walk.append_weight,
        PotentialPaths.Walk.append_weight, hp1_wt, hp2_wt, hp3_wt, hp4_wt]
      have hnat :
          2 + (n - 5) / 2 + (if Even (n - 5) then 0 else 1) + (n - 5) / 2 = n - 3 := by
        by_cases he : Even (n - 5)
        · rcases he with ⟨m, hm⟩
          simp only [show Even (n - 5) from ⟨m, hm⟩, ↓reduceIte]
          omega
        · have hodd : Odd (n - 5) := Nat.not_even_iff_odd.mp he
          rcases hodd with ⟨m, hm⟩
          simp only [he, ↓reduceIte]
          omega
      have hcast_n : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
      by_cases he : Even (n - 5)
      · simp only [he, ↓reduceIte] at hnat ⊢
        have hnatR : (2 : ℝ) + (((n - 5) / 2 : ℕ) : ℝ) + 0 + (((n - 5) / 2 : ℕ) : ℝ) =
            ((n - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [hcast_n] at hnatR
        calc
          2 * H + ((((n - 5) / 2 : ℕ) : ℝ) * H + (0 + (((n - 5) / 2 : ℕ) : ℝ) * H))
              = (2 + (((n - 5) / 2 : ℕ) : ℝ) + 0 + (((n - 5) / 2 : ℕ) : ℝ)) * H := by ring
          _ = ((n : ℝ) - 3) * H := by rw [hnatR]
      · simp only [he, ↓reduceIte] at hnat ⊢
        have hnatR : (2 : ℝ) + (((n - 5) / 2 : ℕ) : ℝ) + 1 + (((n - 5) / 2 : ℕ) : ℝ) =
            ((n - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [hcast_n] at hnatR
        calc
          2 * H + ((((n - 5) / 2 : ℕ) : ℝ) * H + (H + (((n - 5) / 2 : ℕ) : ℝ) * H))
              = (2 + (((n - 5) / 2 : ℕ) : ℝ) + 1 + (((n - 5) / 2 : ℕ) : ℝ)) * H := by ring
          _ = ((n : ℝ) - 3) * H := by rw [hnatR]
    have hw_simple : GaugeAlternating.IsSimpleClosedWalk w := by
      unfold GaugeAlternating.IsSimpleClosedWalk
      rw [show w = pTri1.append (pFwd.append (pTri2.append pBack)) from rfl,
        append_support_tail, append_support_tail, append_support_tail]
      rcases switchBridgeFwd_support_tail_nodup n hn5 (n - 5) le_rfl with ⟨hfwd_nd, hfwd_mem⟩
      have hpFwd_sup : pFwd.support = (switchBridgeFwd n hn5 (n - 5) le_rfl).support :=
        castWalk_support _ _ _
      have hpFwd_tail : pFwd.support.tail = (switchBridgeFwd n hn5 (n - 5) le_rfl).support.tail :=
        congrArg List.tail hpFwd_sup
      have hpFwd_mem : ∀ x ∈ pFwd.support.tail,
          3 ≤ x.1.val ∧ x.1.val ≤ n - 3 ∧ x.2 = decide (Even (x.1.val - 2)) := by
        intro x hx
        rw [hpFwd_tail] at hx
        rcases hfwd_mem x hx with ⟨h3, hle, hsnd⟩
        exact ⟨h3, by omega, hsnd⟩
      have hpFwd_sup_nd : pFwd.support.Nodup := by
        rw [hpFwd_sup, support_eq_cons_tail, List.nodup_cons]
        refine ⟨?_, hfwd_nd⟩
        intro hmem2
        have h3 := (hfwd_mem _ hmem2).1
        dsimp only at h3
        omega
      have hpBack_sup :
          pBack.support = pFwd.support.reverse.map GaugeAlternating.flipVertex := by
        rw [show pBack = castWalk rfl rfl (GaugeAlternating.flipReverse pFwd) from rfl,
          castWalk_support, flipReverse_support]
      have hpBack_nd : pBack.support.tail.Nodup := by
        have hfull : pBack.support.Nodup := by
          rw [hpBack_sup]
          exact (List.nodup_reverse.mpr hpFwd_sup_nd).map flipVertex_inj
        exact hfull.tail
      have hpBack_mem : ∀ x ∈ pBack.support.tail,
          2 ≤ x.1.val ∧ x.1.val ≤ n - 4 ∧ x.2 = !decide (Even (x.1.val - 2)) := by
        intro x hx
        have hfull : x ∈ pBack.support := List.mem_of_mem_tail hx
        rw [hpBack_sup, List.mem_map] at hfull
        rcases hfull with ⟨y, hyrev, rfl⟩
        have hy : y ∈ pFwd.support := List.mem_reverse.mp hyrev
        have hne_end : y ≠ (va, bend) := by
          intro hyeq
          have hhead : pBack.support = (va, !bend) :: pBack.support.tail :=
            support_eq_cons_tail pBack
          have hfull_nd : pBack.support.Nodup := by
            rw [hpBack_sup]
            exact (List.nodup_reverse.mpr hpFwd_sup_nd).map flipVertex_inj
          rw [hhead, List.nodup_cons] at hfull_nd
          have hfx : GaugeAlternating.flipVertex y = (va, !bend) := by
            rw [hyeq]; rfl
          rw [hfx] at hx
          exact hfull_nd.1 hx
        have hy_cases : y = (v2, true) ∨ y ∈ pFwd.support.tail := by
          rw [support_eq_cons_tail pFwd, List.mem_cons] at hy
          exact hy
        rcases hy_cases with rfl | hytail
        · refine ⟨by simp [GaugeAlternating.flipVertex, v2], ?_, ?_⟩
          · simp only [GaugeAlternating.flipVertex, v2]
            have hlt : 2 ≤ n - 4 := by
              by_contra hlt
              have hn5eq : n = 5 := by omega
              apply hne_end
              apply Prod.ext
              · exact Fin.ext (by simp [v2, va, hn5eq])
              · simp [bend, hn5eq]
            exact hlt
          · simp [GaugeAlternating.flipVertex, v2]
        · rcases hpFwd_mem y hytail with ⟨h3, hle, hsnd⟩
          have hlt : y.1.val ≠ n - 3 := by
            intro heqv
            apply hne_end
            apply Prod.ext
            · exact Fin.ext heqv
            · rw [hsnd, heqv]
              have hsub : n - 3 - 2 = n - 5 := by omega
              simp [bend, hsub]
          refine ⟨by simp [GaugeAlternating.flipVertex]; omega,
            by simp [GaugeAlternating.flipVertex]; omega, ?_⟩
          simp [GaugeAlternating.flipVertex, hsnd]
      have hpTri1_tail : pTri1.support.tail = [(v0, true), (v1, false), (v2, true)] := rfl
      have hpTri2_tail : pTri2.support.tail = [(vb, !bend), (vc, bend), (va, !bend)] := rfl
      have hpTri1_nd : pTri1.support.tail.Nodup := by
        rw [hpTri1_tail]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
          (intro h; have hv := congrArg (fun p : Fin n × Bool => p.1.val) h;
           simp [v0, v1, v2] at hv)
      have hpTri2_nd : pTri2.support.tail.Nodup := by
        rw [hpTri2_tail]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
          (intro h; have hv := congrArg (fun p : Fin n × Bool => p.1.val) h;
           simp [va, vb, vc] at hv; omega)
      have h34_nd : (pTri2.support.tail ++ pBack.support.tail).Nodup := by
        rw [List.nodup_append]
        refine ⟨hpTri2_nd, hpBack_nd, ?_⟩
        intro a ha hb
        rcases hpBack_mem a hb with ⟨_, hle, _⟩
        rw [hpTri2_tail] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [va, vb, vc] at hle <;> omega
      have h234_nd : (pFwd.support.tail ++ (pTri2.support.tail ++ pBack.support.tail)).Nodup := by
        rw [List.nodup_append]
        refine ⟨by rw [hpFwd_tail]; exact hfwd_nd, h34_nd, ?_⟩
        intro a ha hb
        rcases hpFwd_mem a ha with ⟨h3, hle, hsnd⟩
        rcases List.mem_append.mp hb with hb1 | hb2
        · rw [hpTri2_tail] at hb1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1
          rcases hb1 with rfl | rfl | rfl
          · simp [vb] at hle; omega
          · simp [vc] at hle; omega
          · simp only [va] at hsnd
            have hsub : n - 3 - 2 = n - 5 := by omega
            rw [hsub] at hsnd
            change (!bend) = bend at hsnd
            cases bend <;> simp at hsnd
        · rcases hpBack_mem a hb2 with ⟨_, _, hsnd2⟩
          rw [hsnd] at hsnd2
          cases decide (Even (a.1.val - 2)) <;> simp at hsnd2
      rw [List.nodup_append]
      refine ⟨hpTri1_nd, h234_nd, ?_⟩
      intro a ha hb
      rw [hpTri1_tail] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases List.mem_append.mp hb with hb1 | hb23
      · rcases hpFwd_mem a hb1 with ⟨h3, _, _⟩
        rcases ha with rfl | rfl | rfl <;> simp [v0, v1, v2] at h3
      · rcases List.mem_append.mp hb23 with hb2 | hb3
        · rw [hpTri2_tail] at hb2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2
          rcases ha with rfl | rfl | rfl <;> rcases hb2 with h | h | h <;>
            (have hv := congrArg (fun p : Fin n × Bool => p.1.val) h;
             simp [v0, v1, v2, va, vb, vc] at hv; try omega)
          · have h2 : (2 : ℕ) = n - 3 := hv
            have hbn5 : n - 5 = 0 := by omega
            have hsnd := congrArg Prod.snd h
            simp [bend, hbn5] at hsnd
        · rcases hpBack_mem a hb3 with ⟨h2, _, hsnd⟩
          rcases ha with rfl | rfl | rfl
          · simp [v0] at h2
          · simp [v1] at h2
          · simp [v2] at hsnd
    refine ⟨(v2, false), w, hw_len, hw_simple, ?_⟩
    rw [hw_wt, abs_of_nonneg]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    exact mul_nonneg (by linarith) hH

/-- Each off-diagonal potential fit of `parityMaxCost n H` has error more than or equal to `H * (n - 3) / (2 * n - 4)`. -/
theorem parityMaxCost_potential_lower {n : ℕ} (hn : 4 ≤ n) {H : ℝ} (hH : 0 ≤ H)
    (p : Fin n → ℝ) (ε : ℝ)
    (hp : ∀ i j : Fin n, i ≠ j → |parityMaxCost n H i j - p i - p j| ≤ ε) :
    H * ((n : ℝ) - 3) / (2 * (n : ℝ) - 4) ≤ ε := by
  obtain ⟨v, w, hwlen, _, hwwt⟩ := parityMaxCost_exists_barbell_walk hn hH
  have hfeas :
      PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := Fin n))
        (GaugePaths.gaugeWeight (parityMaxCost n H) ε) :=
    ⟨GaugePaths.liftPotential p, GaugePaths.isPotential_liftPotential hp⟩
  have h1 : 0 ≤ w.weight (GaugePaths.gaugeWeight (parityMaxCost n H) ε) :=
    PotentialPaths.closed_walk_weight_nonneg_of_feasible hfeas w
  have h2 :
      0 ≤ (GaugeAlternating.reverseWalk w).weight
        (GaugePaths.gaugeWeight (parityMaxCost n H) ε) :=
    PotentialPaths.closed_walk_weight_nonneg_of_feasible hfeas (GaugeAlternating.reverseWalk w)
  rw [GaugeRadius.walk_weight_gaugeWeight] at h1 h2
  rw [GaugeAlternating.reverseWalk_length, GaugeAlternating.reverseWalk_weight_zero] at h2
  have habs :
      |w.weight (GaugePaths.gaugeWeight (parityMaxCost n H) 0)| ≤ (w.length : ℝ) * ε := by
    rw [abs_le]
    constructor <;> linarith
  rw [hwwt, hwlen] at habs
  have hcast : ((2 * n - 4 : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hcast] at habs
  have hden : 0 < 2 * (n : ℝ) - 4 := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hden]
  linarith

/-- For each `n ≥ 4`, the rational parity-maximum table has optimal radius `(n - 3) / (2 * n - 4)`. -/
theorem parityMaxCostQ_optimalRadius {n : ℕ} (hn : 4 ≤ n) :
    GaugeRadius.optimalRadius (parityMaxCostQ n) =
      ((n : ℚ) - 3) / (2 * (n : ℚ) - 4) := by
  apply le_antisymm
  · have hcast : (fun i j : Fin n => (parityMaxCostQ n i j : ℝ)) = parityMaxCost n 1 := by
      funext i j
      dsimp only [parityMaxCostQ, parityMaxCost]
      split_ifs <;> norm_num
    have hsw : ∀ u v x y : Fin n, SwitchLower.PairwiseDistinct4 u v x y →
        |SwitchLower.switchVal (fun i j => (parityMaxCostQ n i j : ℝ)) u v x y| ≤ ((1 : ℚ) : ℝ) := by
      intro u v x y _
      rw [hcast]
      simpa using parityMaxCost_switch_le (by norm_num : (0 : ℝ) ≤ 1) u v x y
    have hup := optimalRadius_le_of_switch_bound (c := parityMaxCostQ n) (H := 1)
      (fun i j _ => parityMaxCostQ_symm n i j) (by norm_num) (by simpa using hn) hsw
    simpa [Fintype.card_fin] using hup
  · set r : ℚ := GaugeRadius.optimalRadius (parityMaxCostQ n)
    obtain ⟨p, hp⟩ :=
      (GaugeRadius.exists_rat_iff_optimalRadius_le
        (fun i j _ => parityMaxCostQ_symm n i j)
        (GaugeRadius.optimalRadius_nonneg (parityMaxCostQ n))).mpr le_rfl
    have hpR : ∀ i j : Fin n, i ≠ j →
        |parityMaxCost n 1 i j - (p i : ℝ) - (p j : ℝ)| ≤ (r : ℝ) := by
      intro i j hij
      have h := hp i j hij
      have hcR : parityMaxCost n 1 i j = (parityMaxCostQ n i j : ℝ) := by
        dsimp only [parityMaxCost, parityMaxCostQ]
        split_ifs <;> norm_num
      rw [hcR]
      exact_mod_cast h
    have hloR := parityMaxCost_potential_lower hn (by norm_num : (0 : ℝ) ≤ 1)
      (fun i => (p i : ℝ)) (r : ℝ) hpR
    have hloR' : ((((n : ℚ) - 3) / (2 * (n : ℚ) - 4) : ℚ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      simpa using hloR
    exact Rat.cast_le.mp hloR'

/-- For each `n ≥ 4` and `H ≥ 0`, the bound `H * (n - 3) / (2 * n - 4)` is sharp on `Fin n`. -/
theorem switch_bound_sharp {n : ℕ} (hn : 4 ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    ∃ c : Fin n → Fin n → ℝ,
      (∀ i j : Fin n, c i j = c j i) ∧
      (∀ u v x y : Fin n, SwitchLower.PairwiseDistinct4 u v x y →
        |SwitchLower.switchVal c u v x y| ≤ H) ∧
      (∃ u v x y : Fin n, SwitchLower.PairwiseDistinct4 u v x y ∧
        |SwitchLower.switchVal c u v x y| = H) ∧
      (∃ p : Fin n → ℝ, ∀ i j : Fin n, i ≠ j →
        |c i j - p i - p j| ≤ H * ((n : ℝ) - 3) / (2 * (n : ℝ) - 4)) ∧
      (∀ (p : Fin n → ℝ) (ε : ℝ),
        (∀ i j : Fin n, i ≠ j → |c i j - p i - p j| ≤ ε) →
        H * ((n : ℝ) - 3) / (2 * (n : ℝ) - 4) ≤ ε) := by
  refine ⟨parityMaxCost n H, parityMaxCost_symm n H,
    fun u v x y _ => parityMaxCost_switch_le hH u v x y,
    parityMaxCost_exists_switch_eq hn hH, ?_, parityMaxCost_potential_lower hn hH⟩
  simpa [Fintype.card_fin] using
    exists_potential_of_switch_bound (c := parityMaxCost n H) (H := H)
      (fun i j _ => parityMaxCost_symm n H i j) hH (by simpa using hn)
      (fun u v x y _ => parityMaxCost_switch_le hH u v x y)

end Sharpness

end GaugeSwitch

#print axioms GaugeSwitch.exists_simple_nonCrossing_negative_walk
#print axioms GaugeSwitch.interval_exists_real_iff_no_short_simple_negative_walk_symm
#print axioms GaugeSwitch.gauge_exists_real_iff_no_short_simple_negative_walk_symm
#print axioms GaugeSwitch.simple_closed_walk_abs_weight_le
#print axioms GaugeSwitch.exists_potential_of_switch_bound
#print axioms GaugeSwitch.optimalRadius_le_of_switch_bound
#print axioms GaugeSwitch.parityMaxCost_symm
#print axioms GaugeSwitch.parityMaxCost_switch_le
#print axioms GaugeSwitch.parityMaxCost_exists_switch_eq
#print axioms GaugeSwitch.parityMaxCost_exists_barbell_walk
#print axioms GaugeSwitch.parityMaxCost_potential_lower
#print axioms GaugeSwitch.parityMaxCostQ_optimalRadius
#print axioms GaugeSwitch.switch_bound_sharp
