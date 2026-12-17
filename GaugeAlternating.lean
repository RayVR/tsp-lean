import GaugeRadius
import GaugeIntervals
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.GCD.Basic

namespace GaugeAlternating

section AlternatingWalks

variable {V : Type*}

/-- Only the first and last signed vertices can coincide in a simple closed walk. -/
def IsSimpleClosedWalk {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v) : Prop :=
  w.support.tail.Nodup

/-- The tail of the support list has length equal to the walk length. -/
theorem walk_support_tail_length {U : Type*} {adj : U → U → Prop} {u v : U}
    (p : PotentialPaths.Walk adj u v) :
    p.support.tail.length = p.length := by
  cases p with
  | nil _ => rfl
  | cons _ q =>
    simp [PotentialPaths.Walk.support, PotentialPaths.Walk.length,
      PotentialPaths.Walk.support_length]

/-- A simple closed gauge walk has length at most `2 * Fintype.card V`. -/
theorem simple_closed_walk_length_le [Fintype V] {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hsimple : IsSimpleClosedWalk w) :
    w.length ≤ 2 * Fintype.card V := by
  rw [← walk_support_tail_length w, ← GaugePaths.card_prod_bool]
  exact hsimple.length_le_card

/-- A zero-length walk has zero weight. -/
theorem walk_weight_eq_zero_of_length_eq_zero {U : Type*} {adj : U → U → Prop}
    {α : Type*} [AddMonoid α] (wt : U → U → α) {u v : U}
    (p : PotentialPaths.Walk adj u v) (hlen : p.length = 0) :
    p.weight wt = 0 := by
  cases p with
  | nil _ => rfl
  | cons _ q => simp [PotentialPaths.Walk.length] at hlen

/-- A gauge walk has even length if and only if its endpoints have the same sign. -/
theorem walk_even_length_iff_snd_eq {u v : V × Bool}
    (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    Even p.length ↔ u.2 = v.2 := by
  induction p with
  | nil _ =>
    simp [PotentialPaths.Walk.length]
  | @cons a b d h q ih =>
    have hab : a.2 ≠ b.2 := h.2
    rw [PotentialPaths.Walk.length, Nat.even_add_one, ih]
    cases ha : a.2 <;> cases hb : b.2 <;> cases hd : d.2 <;> simp_all

/-- Each closed gauge walk has even length. -/
theorem closed_walk_even_length {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v) :
    Even w.length :=
  (walk_even_length_iff_snd_eq w).mpr rfl

/-- Each nonempty closed gauge walk has length `2` or more. -/
theorem closed_walk_two_le_length {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v) (hpos : 1 ≤ w.length) :
    2 ≤ w.length := by
  rcases closed_walk_even_length w with ⟨m, hm⟩
  omega

/-- Each closed gauge walk of length `2` has zero base weight. -/
theorem closed_walk_length_two_base_weight {α : Type*} [AddCommGroup α]
    (c : V → V → α) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hlen : w.length = 2) :
    w.weight (GaugePaths.gaugeWeight c 0) = 0 := by
  cases w with
  | nil _ => simp [PotentialPaths.Walk.length] at hlen
  | @cons a b c₁ h₁ q₁ =>
    cases q₁ with
    | nil _ => simp [PotentialPaths.Walk.length] at hlen
    | @cons b' d c₂ h₂ q₂ =>
      cases q₂ with
      | nil _ =>
        rcases v with ⟨ia, ba⟩
        rcases b with ⟨ib, bb⟩
        have hab : ba ≠ bb := h₁.2
        cases ba <;> cases bb
        · exact False.elim (hab rfl)
        · simp only [PotentialPaths.Walk.weight, GaugePaths.gaugeWeight]
          abel
        · simp only [PotentialPaths.Walk.weight, GaugePaths.gaugeWeight]
          abel
        · exact False.elim (hab rfl)
      | cons _ _ =>
        simp [PotentialPaths.Walk.length] at hlen

/-- A closed gauge walk with nonzero base weight has length `4` or more. -/
theorem closed_walk_four_le_length_of_base_weight_ne_zero {α : Type*} [AddCommGroup α]
    {c : V → V → α} {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hne : w.weight (GaugePaths.gaugeWeight c 0) ≠ 0) :
    4 ≤ w.length := by
  rcases closed_walk_even_length w with ⟨m, hm⟩
  rcases m with _ | m
  · exact False.elim (hne (walk_weight_eq_zero_of_length_eq_zero _ w (by omega)))
  · rcases m with _ | m
    · exact False.elim (hne (closed_walk_length_two_base_weight c w (by omega)))
    · omega

/-- The reverse edge keeps both vertex signs. -/
theorem gaugeAdj_symm {u v : V × Bool} (h : GaugePaths.gaugeAdj u v) :
    GaugePaths.gaugeAdj v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- The reverse of a gauge edge has the negated base weight. -/
theorem gaugeWeight_zero_symm {α : Type*} [AddCommGroup α] (c : V → V → α)
    {u v : V × Bool} (h : GaugePaths.gaugeAdj u v) :
    GaugePaths.gaugeWeight c 0 v u = -GaugePaths.gaugeWeight c 0 u v := by
  rcases u with ⟨a, ba⟩
  rcases v with ⟨b, bb⟩
  have hba : ba ≠ bb := h.2
  cases ba <;> cases bb
  · exact False.elim (hba rfl)
  · simp [GaugePaths.gaugeWeight]
  · simp [GaugePaths.gaugeWeight]
  · exact False.elim (hba rfl)

/-- The reverse walk keeps the vertex signs. -/
def reverseWalk : ∀ {u v : V × Bool},
    PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v →
    PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v u
  | _, _, .nil v => .nil v
  | _, _, .cons h q => (reverseWalk q).snoc (gaugeAdj_symm h)

/-- The reverse of a gauge walk keeps its length. -/
theorem reverseWalk_length {u v : V × Bool}
    (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    (reverseWalk p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ q ih =>
    simp [reverseWalk, PotentialPaths.Walk.snoc_length, PotentialPaths.Walk.length, ih]

/-- The reverse of a gauge walk has the negated base weight. -/
theorem reverseWalk_weight_zero {α : Type*} [AddCommGroup α] (c : V → V → α)
    {u v : V × Bool} (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    (reverseWalk p).weight (GaugePaths.gaugeWeight c 0) =
      -p.weight (GaugePaths.gaugeWeight c 0) := by
  induction p with
  | nil _ => simp [reverseWalk, PotentialPaths.Walk.weight]
  | cons h q ih =>
    rw [reverseWalk, PotentialPaths.Walk.snoc_weight, PotentialPaths.Walk.weight,
      ih, gaugeWeight_zero_symm c h]
    abel

/-- The support of the reverse walk equals the reversed support list. -/
theorem reverseWalk_support {u v : V × Bool}
    (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    (reverseWalk p).support = p.support.reverse := by
  induction p with
  | nil _ => rfl
  | @cons a b d h q ih =>
    have hsnoc :
        ∀ {x y z : V × Bool} (r : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) x y)
          (e : GaugePaths.gaugeAdj y z),
          (r.snoc e).support = r.support ++ [z] := by
      intro x y z r e
      induction r with
      | nil _ => rfl
      | cons _ r' ihr =>
        simp [PotentialPaths.Walk.snoc, PotentialPaths.Walk.append,
          PotentialPaths.Walk.support] at ihr ⊢
        exact ihr e
    rw [reverseWalk, hsnoc, ih, PotentialPaths.Walk.support, List.reverse_cons]

end AlternatingWalks

section Splitting

variable {V : Type*}

/-- A second visit to a signed vertex splits a closed walk into two nonempty closed walks. -/
theorem split_closed_walk_of_not_simple [DecidableEq V] {α : Type*} [AddCommMonoid α]
    (wt : V × Bool → V × Bool → α) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hns : ¬ IsSimpleClosedWalk w) :
    ∃ (x : V × Bool)
      (w₁ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) x x)
      (w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      1 ≤ w₁.length ∧ 1 ≤ w₂.length ∧
      w₁.length + w₂.length = w.length ∧
      w₁.weight wt + w₂.weight wt = w.weight wt := by
  cases w with
  | nil v =>
    exact False.elim (hns (by simp [IsSimpleClosedWalk, PotentialPaths.Walk.support]))
  | @cons _ b _ h q =>
    have hqdup : ¬ q.support.Nodup := by
      simpa [IsSimpleClosedWalk, PotentialPaths.Walk.support] using hns
    rcases PotentialPaths.Walk.extract_closed_subwalk wt q hqdup with
      ⟨x, q₁, c, q₂, hcpos, hlen, hwt⟩
    refine ⟨x, c, (PotentialPaths.Walk.cons h q₁).append q₂, hcpos, ?_, ?_, ?_⟩
    · rw [PotentialPaths.Walk.append_length, PotentialPaths.Walk.length]
      omega
    · rw [PotentialPaths.Walk.append_length, PotentialPaths.Walk.length,
        PotentialPaths.Walk.length]
      omega
    · rw [PotentialPaths.Walk.append_weight, PotentialPaths.Walk.weight,
        PotentialPaths.Walk.weight, ← hwt]
      ac_rfl

/-- A split at a second visit preserves or increases the normalized negative ratio. -/
theorem exists_simple_closed_walk_ratio_ge [DecidableEq V]
    (wt : V × Bool → V × Bool → ℚ) :
    ∀ (n : ℕ) {v : V × Bool} (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      w.length ≤ n → 1 ≤ w.length →
      ∃ (u : V × Bool) (w' : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u u),
        2 ≤ w'.length ∧ Even w'.length ∧ IsSimpleClosedWalk w' ∧
        w'.length ≤ w.length ∧
        -w.weight wt / (w.length : ℚ) ≤ -w'.weight wt / (w'.length : ℚ)
  | 0, _, w, hle, hpos => by omega
  | n + 1, v, w, hle, hpos => by
    by_cases hsimple : IsSimpleClosedWalk w
    · exact ⟨v, w, closed_walk_two_le_length w hpos, closed_walk_even_length w,
        hsimple, le_rfl, le_rfl⟩
    · rcases split_closed_walk_of_not_simple wt w hsimple with
        ⟨x, w₁, w₂, h1pos, h2pos, hsumlen, hsumwt⟩
      have h1lt : w₁.length ≤ n := by omega
      have h2lt : w₂.length ≤ n := by omega
      have hratio :
          -w.weight wt / (w.length : ℚ) ≤ -w₁.weight wt / (w₁.length : ℚ) ∨
          -w.weight wt / (w.length : ℚ) ≤ -w₂.weight wt / (w₂.length : ℚ) := by
        by_contra hboth
        push_neg at hboth
        rcases hboth with ⟨h1, h2⟩
        have hl1 : (0 : ℚ) < (w₁.length : ℚ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1pos
        have hl2 : (0 : ℚ) < (w₂.length : ℚ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h2pos
        have hl : (0 : ℚ) < (w.length : ℚ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
        have hm1 : -w₁.weight wt < -w.weight wt / (w.length : ℚ) * (w₁.length : ℚ) :=
          (div_lt_iff₀ hl1).mp h1
        have hm2 : -w₂.weight wt < -w.weight wt / (w.length : ℚ) * (w₂.length : ℚ) :=
          (div_lt_iff₀ hl2).mp h2
        have hlenq : (w₁.length : ℚ) + (w₂.length : ℚ) = (w.length : ℚ) := by
          exact_mod_cast hsumlen
        have hmul :
            -w.weight wt / (w.length : ℚ) * ((w₁.length : ℚ) + (w₂.length : ℚ)) =
              -w.weight wt := by
          rw [hlenq]
          exact div_mul_cancel₀ _ (ne_of_gt hl)
        linarith
      rcases hratio with h1 | h2
      · rcases exists_simple_closed_walk_ratio_ge wt n w₁ h1lt h1pos with
          ⟨u, w', h2le, heven, hsimp, hle', hrat'⟩
        exact ⟨u, w', h2le, heven, hsimp, by omega, le_trans h1 hrat'⟩
      · rcases exists_simple_closed_walk_ratio_ge wt n w₂ h2lt h2pos with
          ⟨u, w', h2le, heven, hsimp, hle', hrat'⟩
        exact ⟨u, w', h2le, heven, hsimp, by omega, le_trans h2 hrat'⟩

/-- A split at a second visit preserves or increases the absolute normalized witness. -/
theorem exists_simple_closed_walk_abs_ratio_ge [DecidableEq V]
    (c : V → V → ℚ) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hpos : 1 ≤ w.length) :
    ∃ (u : V × Bool) (w' : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u u),
      2 ≤ w'.length ∧ Even w'.length ∧ IsSimpleClosedWalk w' ∧
      w'.length ≤ w.length ∧
      |w.weight (GaugePaths.gaugeWeight c 0)| / (w.length : ℚ) ≤
        -w'.weight (GaugePaths.gaugeWeight c 0) / (w'.length : ℚ) := by
  rcases le_total (w.weight (GaugePaths.gaugeWeight c 0)) 0 with hle | hge
  · rcases exists_simple_closed_walk_ratio_ge (GaugePaths.gaugeWeight c 0) w.length w le_rfl hpos with
      ⟨u, w', h2le, heven, hsimp, hlen, hrat⟩
    refine ⟨u, w', h2le, heven, hsimp, hlen, ?_⟩
    rwa [abs_of_nonpos hle]
  · let wr := reverseWalk w
    have hwr_len : wr.length = w.length := reverseWalk_length w
    have hwr_wt : wr.weight (GaugePaths.gaugeWeight c 0) = -w.weight (GaugePaths.gaugeWeight c 0) :=
      reverseWalk_weight_zero c w
    rcases exists_simple_closed_walk_ratio_ge (GaugePaths.gaugeWeight c 0) wr.length wr le_rfl
        (hwr_len.symm ▸ hpos) with
      ⟨u, w', h2le, heven, hsimp, hlen, hrat⟩
    refine ⟨u, w', h2le, heven, hsimp, hwr_len ▸ hlen, ?_⟩
    rw [abs_of_nonneg hge]
    simpa [hwr_len, hwr_wt] using hrat

/-- Each negative closed gauge walk contains a simple negative closed gauge walk. -/
theorem exists_simple_negative_closed_walk [DecidableEq V]
    (wt : V × Bool → V × Bool → ℚ) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hneg : w.weight wt < 0) :
    ∃ (u : V × Bool) (w' : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u u),
      2 ≤ w'.length ∧ Even w'.length ∧ IsSimpleClosedWalk w' ∧
      w'.length ≤ w.length ∧ w'.weight wt < 0 := by
  have hpos : 1 ≤ w.length := by
    by_contra hlt
    have h0 : w.length = 0 := by omega
    have hz : w.weight wt = 0 := walk_weight_eq_zero_of_length_eq_zero wt w h0
    linarith
  rcases exists_simple_closed_walk_ratio_ge wt w.length w le_rfl hpos with
    ⟨u, w', h2le, heven, hsimp, hlen, hrat⟩
  have hl : (0 : ℚ) < (w.length : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
  have hl' : (0 : ℚ) < (w'.length : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) h2le
  have hratio_pos : 0 < -w.weight wt / (w.length : ℚ) := div_pos (neg_pos.mpr hneg) hl
  have hratio'_pos : 0 < -w'.weight wt / (w'.length : ℚ) := lt_of_lt_of_le hratio_pos hrat
  have hneg' : w'.weight wt < 0 := by
    have hnum : 0 < -w'.weight wt := (div_pos_iff_of_pos_right hl').mp hratio'_pos
    linarith
  exact ⟨u, w', h2le, heven, hsimp, hlen, hneg'⟩

end Splitting

section GeneralObstructions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The gauge difference graph is feasible at `GaugeRadius.optimalRadius c`. -/
theorem optimalRadius_feasible (c : V → V → ℚ) :
    PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := V))
      (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) := by
  rcases PotentialPaths.bfPotential_dichotomy_rat (GaugePaths.gaugeAdj (V := V))
      (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) with hpot | ⟨v, w, hpos, hlen, hneg⟩
  · exact ⟨_, hpot⟩
  · rw [GaugePaths.card_prod_bool] at hlen
    exact False.elim (not_lt_of_ge
      (GaugeRadius.closed_walk_weight_nonneg_of_optimalRadius_le (c := c) le_rfl w hpos hlen) hneg)

/-- Each closed gauge walk has nonnegative adjusted weight at `GaugeRadius.optimalRadius c`. -/
theorem closed_walk_weight_nonneg_at_optimalRadius (c : V → V → ℚ) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v) :
    0 ≤ w.weight (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) :=
  PotentialPaths.closed_walk_weight_nonneg_of_feasible (optimalRadius_feasible c) w

/-- Each nonempty closed gauge walk has normalized absolute base weight at most `GaugeRadius.optimalRadius c`. -/
theorem walk_abs_ratio_le_optimalRadius (c : V → V → ℚ) {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hpos : 1 ≤ w.length) :
    |w.weight (GaugePaths.gaugeWeight c 0)| / (w.length : ℚ) ≤ GaugeRadius.optimalRadius c := by
  have hl : (0 : ℚ) < (w.length : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
  have h1 : 0 ≤ w.weight (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) :=
    closed_walk_weight_nonneg_at_optimalRadius c w
  rw [GaugeRadius.walk_weight_gaugeWeight] at h1
  have h2 : 0 ≤ (reverseWalk w).weight (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) :=
    closed_walk_weight_nonneg_at_optimalRadius c (reverseWalk w)
  rw [GaugeRadius.walk_weight_gaugeWeight, reverseWalk_length, reverseWalk_weight_zero] at h2
  have habs : |w.weight (GaugePaths.gaugeWeight c 0)| ≤
      (w.length : ℚ) * GaugeRadius.optimalRadius c := by
    rw [abs_le]
    constructor <;> linarith
  exact (div_le_iff₀ hl).mpr (by linarith)

/-- When `GaugeRadius.optimalRadius c` is positive, a single simple closed even walk reaches it. -/
theorem exists_simple_tight_walk_of_pos {c : V → V → ℚ}
    (hpos : 0 < GaugeRadius.optimalRadius c) :
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      4 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ Even w.length ∧
      IsSimpleClosedWalk w ∧
      w.weight (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) = 0 ∧
      -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) = GaugeRadius.optimalRadius c ∧
      |w.weight (GaugePaths.gaugeWeight c 0)| / (w.length : ℚ) = GaugeRadius.optimalRadius c := by
  rcases GaugeRadius.exists_zero_weight_closed_walk_of_pos hpos with
    ⟨v₀, w₀, hw₀pos, hw₀len, hw₀zero⟩
  have hw₀rat :
      -w₀.weight (GaugePaths.gaugeWeight c 0) / (w₀.length : ℚ) = GaugeRadius.optimalRadius c := by
    have hl : (w₀.length : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hw₀pos)
    rw [GaugeRadius.walk_weight_gaugeWeight] at hw₀zero
    have hneg : -w₀.weight (GaugePaths.gaugeWeight c 0) =
        (w₀.length : ℚ) * GaugeRadius.optimalRadius c := by linarith
    rw [hneg, mul_div_cancel_left₀ _ hl]
  rcases exists_simple_closed_walk_ratio_ge (GaugePaths.gaugeWeight c 0) w₀.length w₀ le_rfl hw₀pos with
    ⟨v, w, hw2, hweven, hwsimple, hwle, hwrat⟩
  have hwlen : w.length ≤ 2 * Fintype.card V := le_trans hwle hw₀len
  have hup :
      -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) ≤ GaugeRadius.optimalRadius c :=
    GaugeRadius.walk_ratio_le_optimalRadius c w (by omega) hwlen
  have hlo :
      GaugeRadius.optimalRadius c ≤ -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) := by
    rwa [← hw₀rat]
  have heq :
      -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) = GaugeRadius.optimalRadius c :=
    le_antisymm hup hlo
  have hwlpos : (0 : ℚ) < (w.length : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hw2
  have hbase_neg : w.weight (GaugePaths.gaugeWeight c 0) < 0 := by
    have hnum : 0 < -w.weight (GaugePaths.gaugeWeight c 0) :=
      (div_pos_iff_of_pos_right hwlpos).mp (heq.symm ▸ hpos)
    linarith
  have hw4 : 4 ≤ w.length :=
    closed_walk_four_le_length_of_base_weight_ne_zero w (ne_of_lt hbase_neg)
  have hzero : w.weight (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) = 0 := by
    rw [GaugeRadius.walk_weight_gaugeWeight, ← heq, mul_div_cancel₀ _ (ne_of_gt hwlpos)]
    ring
  have habs :
      |w.weight (GaugePaths.gaugeWeight c 0)| / (w.length : ℚ) = GaugeRadius.optimalRadius c := by
    rw [abs_of_neg hbase_neg, heq]
  exact ⟨v, w, hw4, hwlen, hweven, hwsimple, hzero, heq, habs⟩

/-- The optimal radius is the maximum of zero and the absolute normalized weights of simple closed walks. -/
theorem optimalRadius_le_iff_simple (c : V → V → ℚ) (r : ℚ) :
    GaugeRadius.optimalRadius c ≤ r ↔
      0 ≤ r ∧
      ∀ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
        4 ≤ w.length → w.length ≤ 2 * Fintype.card V → Even w.length →
        IsSimpleClosedWalk w →
        |w.weight (GaugePaths.gaugeWeight c 0)| / (w.length : ℚ) ≤ r := by
  constructor
  · intro hr
    refine ⟨le_trans (GaugeRadius.optimalRadius_nonneg c) hr, ?_⟩
    intro v w hw4 _ _ _
    exact le_trans (walk_abs_ratio_le_optimalRadius c w (by omega)) hr
  · rintro ⟨hr0, hall⟩
    rcases eq_or_lt_of_le (GaugeRadius.optimalRadius_nonneg c) with hzero | hpos
    · rwa [← hzero]
    · rcases exists_simple_tight_walk_of_pos hpos with
        ⟨v, w, hw4, hwlen, hweven, hwsimple, _, _, habs⟩
      rw [← habs]
      exact hall v w hw4 hwlen hweven hwsimple

omit [Fintype V] [DecidableEq V] in
/-- Integer casts of `c` give the integer cast of `GaugePaths.gaugeWeight c 0`. -/
theorem gaugeWeight_zero_cast_int (c : V → V → ℤ) (u v : V × Bool) :
    GaugePaths.gaugeWeight (fun i j => (c i j : ℚ)) 0 u v =
      ((GaugePaths.gaugeWeight c 0 u v : ℤ) : ℚ) := by
  cases hu : u.2 <;> cases hv : v.2 <;> simp [GaugePaths.gaugeWeight, hu, hv]

omit [Fintype V] [DecidableEq V] in
/-- The base weight of a gauge walk on an integer table is an integer cast. -/
theorem walk_weight_gaugeWeight_zero_int (c : V → V → ℤ) {u v : V × Bool}
    (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    p.weight (GaugePaths.gaugeWeight (fun i j => (c i j : ℚ)) 0) =
      ((p.weight (GaugePaths.gaugeWeight c 0) : ℤ) : ℚ) := by
  induction p with
  | nil _ => simp [PotentialPaths.Walk.weight]
  | cons _ q ih =>
    simp [PotentialPaths.Walk.weight, gaugeWeight_zero_cast_int, ih]

/-- The reduced denominator of `(a : ℚ) / (b : ℚ)` divides `b` when `0 < b`. -/
theorem rat_den_dvd_of_int_div (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (((a : ℚ) / (b : ℚ)).den) ∣ b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  have hmulQ : q * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ (a : ℚ) hbne
  have hqnum : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have heqQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    calc
      (q.num : ℚ) * (b : ℚ) = (q * (q.den : ℚ)) * (b : ℚ) := by rw [hqnum]
      _ = (q * (b : ℚ)) * (q.den : ℚ) := by ring
      _ = (a : ℚ) * (q.den : ℚ) := by rw [hmulQ]
  have heqZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast heqQ
  have hdvdZ : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
  have hdvdN : q.den ∣ q.num.natAbs * b := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_mul] using hnat
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvdN

/-- For an integer table with positive optimal radius, the reduced denominator divides an even length in `[4, 2n]`. -/
theorem int_optimalRadius_den_dvd_even_length (c : V → V → ℤ)
    (hpos : 0 < GaugeRadius.optimalRadius (fun i j => (c i j : ℚ))) :
    ∃ L : ℕ, 4 ≤ L ∧ L ≤ 2 * Fintype.card V ∧ Even L ∧
      (GaugeRadius.optimalRadius (fun i j => (c i j : ℚ))).den ∣ L := by
  rcases exists_simple_tight_walk_of_pos hpos with
    ⟨_, w, hw4, hwlen, hweven, _, _, hrat, _⟩
  refine ⟨w.length, hw4, hwlen, hweven, ?_⟩
  rw [← hrat, walk_weight_gaugeWeight_zero_int]
  simpa using rat_den_dvd_of_int_div (-w.weight (GaugePaths.gaugeWeight c 0)) (by omega : 0 < w.length)

/-- For integer data on `n` vertices, the denominator of the optimal radius is at most `2n` when `n > 0`. -/
theorem int_optimalRadius_den_le [Nonempty V] (c : V → V → ℤ) :
    (GaugeRadius.optimalRadius (fun i j => (c i j : ℚ))).den ≤ 2 * Fintype.card V := by
  rcases eq_or_lt_of_le (GaugeRadius.optimalRadius_nonneg (fun i j => (c i j : ℚ))) with hzero | hpos
  · rw [← hzero]
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
    simpa using (by omega : 1 ≤ 2 * Fintype.card V)
  · rcases int_optimalRadius_den_dvd_even_length c hpos with ⟨L, hL4, hLle, _, hdvd⟩
    exact le_trans (Nat.le_of_dvd (by omega) hdvd) hLle

/-- When `GaugeIntervals.solve` returns `none`, a simple closed even walk has negative weight. -/
theorem interval_solve_none_implies_simple_negative_walk {l u : V → V → ℚ}
    (hnone : GaugeIntervals.solve l u = none) :
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      2 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ Even w.length ∧
      IsSimpleClosedWalk w ∧ w.weight (GaugeIntervals.intervalWeight l u) < 0 := by
  rcases GaugeIntervals.solve_none_implies_negative_walk hnone with ⟨v₀, w₀, _, hw₀len, hw₀neg⟩
  rcases exists_simple_negative_closed_walk (GaugeIntervals.intervalWeight l u) w₀ hw₀neg with
    ⟨v, w, hw2, hweven, hwsimple, hwle, hwneg⟩
  exact ⟨v, w, hw2, le_trans hwle hw₀len, hweven, hwsimple, hwneg⟩

/-- A rational interval potential exists if and only if no simple closed even walk has negative weight. -/
theorem interval_exists_rat_iff_no_simple_negative_walk {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℚ, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          2 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ Even w.length ∧
          IsSimpleClosedWalk w ∧ w.weight (GaugeIntervals.intervalWeight l u) < 0 := by
  rw [GaugeIntervals.exists_rat_iff_no_negative_walk hl hu]
  constructor
  · intro hno ⟨v, w, hw2, hwlen, _, _, hwneg⟩
    exact hno ⟨v, w, by omega, hwlen, hwneg⟩
  · intro hno ⟨v₀, w₀, _, hw₀len, hw₀neg⟩
    rcases exists_simple_negative_closed_walk (GaugeIntervals.intervalWeight l u) w₀ hw₀neg with
      ⟨v, w, hw2, hweven, hwsimple, hwle, hwneg⟩
    exact hno ⟨v, w, hw2, le_trans hwle hw₀len, hweven, hwsimple, hwneg⟩

/-- A real interval potential exists if and only if no simple closed even walk has negative weight. -/
theorem interval_exists_real_iff_no_simple_negative_walk {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j → (l i j : ℝ) ≤ p i + p j ∧ p i + p j ≤ (u i j : ℝ)) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          2 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ Even w.length ∧
          IsSimpleClosedWalk w ∧ w.weight (GaugeIntervals.intervalWeight l u) < 0 :=
  (GaugeIntervals.exists_rat_iff_exists_real hl hu).symm.trans
    (interval_exists_rat_iff_no_simple_negative_walk hl hu)

end GeneralObstructions

section SymmetricObstruction

variable {V : Type*}

/-- The opposite signed vertex has the complementary Boolean sign. -/
def flipVertex (x : V × Bool) : V × Bool :=
  (x.1, !x.2)

theorem flipVertex_flipVertex (x : V × Bool) : flipVertex (flipVertex x) = x := by
  rcases x with ⟨a, b⟩
  cases b <;> rfl

theorem gaugeAdj_flipVertex {u v : V × Bool} (h : GaugePaths.gaugeAdj u v) :
    GaugePaths.gaugeAdj (flipVertex v) (flipVertex u) := by
  rcases u with ⟨a, ba⟩
  rcases v with ⟨b, bb⟩
  rcases h with ⟨hab, hba⟩
  refine ⟨hab.symm, ?_⟩
  cases ba <;> cases bb <;> simp_all [flipVertex]

/-- The reverse walk with opposite signs exchanges the two copies of each base vertex. -/
def flipReverse : ∀ {u v : V × Bool},
    PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v →
    PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) (flipVertex v) (flipVertex u)
  | _, _, .nil v => .nil (flipVertex v)
  | _, _, .cons h q => (flipReverse q).snoc (gaugeAdj_flipVertex h)

theorem flipReverse_length {u v : V × Bool}
    (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    (flipReverse p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ q ih =>
    simp [flipReverse, PotentialPaths.Walk.snoc_length, PotentialPaths.Walk.length, ih]

/-- The sign-flipped reverse walk keeps the walk weight for flip-symmetric edge weights. -/
theorem flipReverse_weight {α : Type*} [AddCommMonoid α] (wt : V × Bool → V × Bool → α)
    (hwt : ∀ u v : V × Bool, GaugePaths.gaugeAdj u v → wt (flipVertex v) (flipVertex u) = wt u v)
    {u v : V × Bool} (p : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u v) :
    (flipReverse p).weight wt = p.weight wt := by
  induction p with
  | nil _ => simp [flipReverse, PotentialPaths.Walk.weight]
  | cons h q ih =>
    rw [flipReverse, PotentialPaths.Walk.snoc_weight, PotentialPaths.Walk.weight,
      ih, hwt _ _ h, add_comm]

/-- Symmetric off-diagonal data give flip-symmetric gauge weights. -/
theorem gaugeWeight_flipVertex_symm {α : Type*} [AddGroup α] {c : V → V → α} (r : α)
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) :
    ∀ u v : V × Bool, GaugePaths.gaugeAdj u v →
      GaugePaths.gaugeWeight c r (flipVertex v) (flipVertex u) =
        GaugePaths.gaugeWeight c r u v := by
  intro u v huv
  rcases u with ⟨a, ba⟩
  rcases v with ⟨b, bb⟩
  rcases huv with ⟨hab, hba⟩
  cases ba <;> cases bb
  · exact False.elim (hba rfl)
  · simp [flipVertex, GaugePaths.gaugeWeight, hc a b hab]
  · simp [flipVertex, GaugePaths.gaugeWeight, hc a b hab]
  · exact False.elim (hba rfl)

/-- Symmetric interval tables give flip-symmetric interval weights. -/
theorem intervalWeight_flipVertex_symm {α : Type*} [Neg α] [Zero α] {l u : V → V → α}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    ∀ x y : V × Bool, GaugePaths.gaugeAdj x y →
      GaugeIntervals.intervalWeight l u (flipVertex y) (flipVertex x) =
        GaugeIntervals.intervalWeight l u x y := by
  intro x y hxy
  rcases x with ⟨a, ba⟩
  rcases y with ⟨b, bb⟩
  rcases hxy with ⟨hab, hba⟩
  cases ba <;> cases bb
  · exact False.elim (hba rfl)
  · simp [flipVertex, GaugeIntervals.intervalWeight, hu a b hab]
  · simp [flipVertex, GaugeIntervals.intervalWeight, hl a b hab]
  · exact False.elim (hba rfl)

private theorem walk_support_getElem_zero {U : Type*} {adj : U → U → Prop} {u z : U}
    (p : PotentialPaths.Walk adj u z) :
    p.support[0]'(by rw [p.support_length]; omega) = u := by
  cases p <;> rfl

private theorem walk_support_getElem_last {U : Type*} {adj : U → U → Prop} {u z : U}
    (p : PotentialPaths.Walk adj u z) :
    p.support[p.length]'(by rw [p.support_length]; omega) = z := by
  induction p with
  | nil _ => rfl
  | cons _ q ih =>
    simpa [PotentialPaths.Walk.support, PotentialPaths.Walk.length] using ih

private theorem walk_support_getElem_adj {U : Type*} {adj : U → U → Prop} {u z : U}
    (p : PotentialPaths.Walk adj u z) :
    ∀ (i : ℕ) (hi : i < p.length),
      adj (p.support[i]'(by rw [p.support_length]; omega))
        (p.support[i + 1]'(by rw [p.support_length]; omega)) := by
  induction p with
  | nil _ =>
    intro i hi
    simp [PotentialPaths.Walk.length] at hi
  | cons h q ih =>
    intro i hi
    cases i with
    | zero =>
      simpa [PotentialPaths.Walk.support, walk_support_getElem_zero] using h
    | succ i' =>
      have hi' : i' < q.length := by
        simp [PotentialPaths.Walk.length] at hi
        omega
      simpa [PotentialPaths.Walk.support] using ih i' hi'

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

private theorem walk_split_at_nat {U : Type*} {adj : U → U → Prop}
    {α : Type*} [AddCommMonoid α] (wt : U → U → α) {u z : U}
    (p : PotentialPaths.Walk adj u z) :
    ∀ (k : ℕ) (hk : k ≤ p.length),
      ∃ (p₁ : PotentialPaths.Walk adj u (p.support[k]'(by rw [p.support_length]; omega)))
        (p₂ : PotentialPaths.Walk adj (p.support[k]'(by rw [p.support_length]; omega)) z),
        p₁.length = k ∧
        p₁.length + p₂.length = p.length ∧
        p₁.weight wt + p₂.weight wt = p.weight wt ∧
        ∀ (t : ℕ) (ht : t ≤ p₂.length) (hkt : k + t ≤ p.length),
          p₂.support[t]'(by rw [p₂.support_length]; omega) =
            p.support[k + t]'(by rw [p.support_length]; omega) := by
  induction p with
  | nil v =>
    intro k hk
    have hk0 : k = 0 := by simp [PotentialPaths.Walk.length] at hk; omega
    subst hk0
    refine ⟨.nil v, .nil v, rfl, rfl, by simp [PotentialPaths.Walk.weight], ?_⟩
    intro t ht _
    have ht0 : t = 0 := by simp [PotentialPaths.Walk.length] at ht; omega
    subst ht0
    rfl
  | @cons a b d h q ih =>
    intro k hk
    cases k with
    | zero =>
      refine ⟨.nil a, .cons h q, rfl, by simp [PotentialPaths.Walk.length],
        by simp [PotentialPaths.Walk.weight, PotentialPaths.Walk.support], ?_⟩
      intro t _ _
      simp
    | succ k' =>
      have hk' : k' ≤ q.length := by
        simp [PotentialPaths.Walk.length] at hk
        omega
      rcases ih k' hk' with ⟨q₁, q₂, hlen1, hsumlen, hsumwt, hsup⟩
      refine ⟨.cons h q₁, q₂, ?_, ?_, ?_, ?_⟩
      · simp [PotentialPaths.Walk.length, hlen1]
      · simp [PotentialPaths.Walk.length]
        omega
      · simp [PotentialPaths.Walk.weight, ← hsumwt, add_assoc]
      · intro t ht hkt
        have hstep := hsup t ht (by simp [PotentialPaths.Walk.length] at hkt; omega)
        have hidx : k' + 1 + t = (k' + t) + 1 := by omega
        simpa [PotentialPaths.Walk.support, hidx] using hstep

/-- Indices below `w.length` in a simple closed walk point to distinct signed vertices. -/
theorem simple_closed_walk_support_inj {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hsimple : IsSimpleClosedWalk w)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    (heq : w.support[i]'(by rw [w.support_length]; omega) =
      w.support[j]'(by rw [w.support_length]; omega)) :
    i = j := by
  cases w with
  | nil _ => simp [PotentialPaths.Walk.length] at hi
  | @cons _ b _ h q =>
    have hqnd : q.support.Nodup := by
      simpa [IsSimpleClosedWalk, PotentialPaths.Walk.support] using hsimple
    have hqlen : q.support.length = q.length + 1 := q.support_length
    let idx : ℕ → ℕ := fun t => if t = 0 then q.length else t - 1
    have hget : ∀ (t : ℕ) (ht : t < (PotentialPaths.Walk.cons h q).length),
        q.support[idx t]'(by
          simp only [idx, PotentialPaths.Walk.length] at ht ⊢
          split <;> omega) =
          (PotentialPaths.Walk.cons h q).support[t]'(by
            rw [(PotentialPaths.Walk.cons h q).support_length]; omega) := by
      intro t ht
      cases t with
      | zero =>
        simp only [idx, ↓reduceIte, PotentialPaths.Walk.support, List.getElem_cons_zero]
        exact walk_support_getElem_last q
      | succ t' =>
        simp [idx, PotentialPaths.Walk.support]
    have hqeq :
        q.support[idx i]'(by
          simp only [idx, PotentialPaths.Walk.length] at hi ⊢
          split <;> omega) =
        q.support[idx j]'(by
          simp only [idx, PotentialPaths.Walk.length] at hj ⊢
          split <;> omega) := by
      rw [hget i hi, hget j hj, heq]
    have hidx_eq : idx i = idx j := (List.Nodup.getElem_inj_iff hqnd).mp hqeq
    simp only [idx, PotentialPaths.Walk.length] at hi hj hidx_eq
    split at hidx_eq <;> split at hidx_eq <;> omega

/-- No two opposite-sign pairs of base vertices cross in this closed gauge walk. -/
def IsNonCrossing {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v) : Prop :=
  ∀ (i j k l : ℕ) (_hij : i < j) (_hjk : j < k) (_hkl : k < l) (_hl : l < w.length),
    (w.support[i]'(by rw [w.support_length]; omega)).1 =
      (w.support[k]'(by rw [w.support_length]; omega)).1 →
    (w.support[j]'(by rw [w.support_length]; omega)).1 ≠
      (w.support[l]'(by rw [w.support_length]; omega)).1

private theorem eq_flipVertex_of_fst_eq_of_ne {x y : V × Bool}
    (hfst : x.1 = y.1) (hne : x ≠ y) : y = flipVertex x := by
  rcases x with ⟨a, ba⟩
  rcases y with ⟨c, bc⟩
  simp only at hfst
  subst hfst
  cases ba <;> cases bc <;> simp_all [flipVertex]

private theorem split_four_segments {α : Type*} [AddCommMonoid α]
    (wt : V × Bool → V × Bool → α)
    (hwt : ∀ u v : V × Bool, GaugePaths.gaugeAdj u v → wt (flipVertex v) (flipVertex u) = wt u v)
    {v u₁ u₂ : V × Bool}
    (P0 : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v u₁)
    (A : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₁ u₂)
    (B : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₂ (flipVertex u₁))
    (C : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) (flipVertex u₁) (flipVertex u₂))
    (P4 : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) (flipVertex u₂) v) :
    ∃ (w₁ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₁ u₁)
      (w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₂ u₂),
      w₁.length = A.length + C.length ∧
      w₂.length = B.length + P4.length + P0.length ∧
      w₁.weight wt + w₂.weight wt =
        P0.weight wt + (A.weight wt + (B.weight wt + (C.weight wt + P4.weight wt))) := by
  let D : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) (flipVertex u₂) u₁ := P4.append P0
  let C_rev : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₂ u₁ :=
    castWalk (flipVertex_flipVertex u₂) (flipVertex_flipVertex u₁) (flipReverse C)
  let D_rev : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) (flipVertex u₁) u₂ :=
    castWalk rfl (flipVertex_flipVertex u₂) (flipReverse D)
  refine ⟨A.append C_rev, B.append D_rev, ?_, ?_, ?_⟩
  · simp [C_rev, PotentialPaths.Walk.append_length, castWalk_length, flipReverse_length]
  · simp [D_rev, D, PotentialPaths.Walk.append_length, castWalk_length, flipReverse_length,
      Nat.add_assoc]
  · simp only [C_rev, D_rev, D, PotentialPaths.Walk.append_weight, castWalk_weight,
      flipReverse_weight wt hwt]
    ac_rfl

/-- A crossing pair in a simple closed walk splits the walk into two shorter nonempty closed walks. -/
theorem split_of_not_nonCrossing {α : Type*} [AddCommMonoid α]
    (wt : V × Bool → V × Bool → α)
    (hwt : ∀ u v : V × Bool, GaugePaths.gaugeAdj u v → wt (flipVertex v) (flipVertex u) = wt u v)
    {v : V × Bool} (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hsimple : IsSimpleClosedWalk w) (hcross : ¬ IsNonCrossing w) :
    ∃ (u₁ u₂ : V × Bool)
      (w₁ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₁ u₁)
      (w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₂ u₂),
      1 ≤ w₁.length ∧ 1 ≤ w₂.length ∧
      w₁.length + w₂.length = w.length ∧
      w₁.weight wt + w₂.weight wt = w.weight wt := by
  unfold IsNonCrossing at hcross
  push_neg at hcross
  rcases hcross with ⟨i, j, k, l, hij, hjk, hkl, hl, hik, hjl⟩
  have hi_le : i ≤ w.length := by omega
  rcases walk_split_at_nat wt w i hi_le with ⟨P0, R1, hP0len, hlen1, hwt1, hsup1⟩
  have hjR1 : j - i ≤ R1.length := by omega
  rcases walk_split_at_nat wt R1 (j - i) hjR1 with ⟨A, R2, hAlen, hlen2, hwt2, hsup2⟩
  have hkR2 : k - j ≤ R2.length := by omega
  rcases walk_split_at_nat wt R2 (k - j) hkR2 with ⟨B, R3, hBlen, hlen3, hwt3, hsup3⟩
  have hlR3 : l - k ≤ R3.length := by omega
  rcases walk_split_at_nat wt R3 (l - k) hlR3 with ⟨C, P4, hClen, hlen4, hwt4, _⟩
  let xi : V × Bool := w.support[i]'(by rw [w.support_length]; omega)
  let xj : V × Bool := R1.support[j - i]'(by rw [R1.support_length]; exact Nat.lt_succ_of_le hjR1)
  let xk : V × Bool := R2.support[k - j]'(by rw [R2.support_length]; exact Nat.lt_succ_of_le hkR2)
  let xl : V × Bool := R3.support[l - k]'(by rw [R3.support_length]; exact Nat.lt_succ_of_le hlR3)
  have hxj_eq : xj = w.support[j]'(by rw [w.support_length]; omega) := by
    have h1 := hsup1 (j - i) hjR1 (by omega)
    have hidx : i + (j - i) = j := by omega
    simpa [xj, hidx] using h1
  have hxk_eq : xk = w.support[k]'(by rw [w.support_length]; omega) := by
    have h2 := hsup2 (k - j) hkR2 (by omega)
    have h1 := hsup1 (j - i + (k - j)) (by omega) (by omega)
    have hidx : i + (j - i + (k - j)) = k := by omega
    exact h2.trans (by simpa [hidx] using h1)
  have hxl_eq : xl = w.support[l]'(by rw [w.support_length]; omega) := by
    have h3 := hsup3 (l - k) hlR3 (by omega)
    have h2 := hsup2 (k - j + (l - k)) (by omega) (by omega)
    have h1 := hsup1 (j - i + (k - j + (l - k))) (by omega) (by omega)
    have hidx : i + (j - i + (k - j + (l - k))) = l := by omega
    exact h3.trans (h2.trans (by simpa [hidx] using h1))
  have hxk_flip : xk = flipVertex xi := by
    refine eq_flipVertex_of_fst_eq_of_ne (by simpa [xi, hxk_eq] using hik) ?_
    intro heq
    have hidx := simple_closed_walk_support_inj w hsimple (i := i) (j := k)
      (by omega) (by omega) (by simpa [xi, hxk_eq] using heq)
    omega
  have hxl_flip : xl = flipVertex xj := by
    refine eq_flipVertex_of_fst_eq_of_ne (by simpa [hxj_eq, hxl_eq] using hjl) ?_
    intro heq
    have hidx := simple_closed_walk_support_inj w hsimple (i := j) (j := l)
      (by omega) (by omega) (by simpa [hxj_eq, hxl_eq] using heq)
    omega
  have htot_wt : P0.weight wt + (A.weight wt + (B.weight wt + (C.weight wt + P4.weight wt))) =
      w.weight wt := by
    rw [hwt4, hwt3, hwt2, hwt1]
  let hB : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) xj (flipVertex xi) :=
    castWalk rfl hxk_flip B
  let hC : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) (flipVertex xi) (flipVertex xj) :=
    castWalk hxk_flip hxl_flip C
  let hP4 : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) (flipVertex xj) v :=
    castWalk hxl_flip rfl P4
  rcases split_four_segments wt hwt P0 A hB hC hP4 with ⟨w₁, w₂, hw₁len, hw₂len, hwwt⟩
  have hBlen' : hB.length = B.length := castWalk_length rfl hxk_flip B
  have hClen' : hC.length = C.length := castWalk_length hxk_flip hxl_flip C
  have hP4len' : hP4.length = P4.length := castWalk_length hxl_flip rfl P4
  have hBwt' : hB.weight wt = B.weight wt := castWalk_weight wt rfl hxk_flip B
  have hCwt' : hC.weight wt = C.weight wt := castWalk_weight wt hxk_flip hxl_flip C
  have hP4wt' : hP4.weight wt = P4.weight wt := castWalk_weight wt hxl_flip rfl P4
  refine ⟨xi, xj, w₁, w₂, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · rw [hwwt, hBwt', hCwt', hP4wt', htot_wt]

/-- For flip-symmetric weights, walk splits keep or increase the ratio up to a simple non-crossing closed walk. -/
theorem exists_simple_nonCrossing_ratio_ge [DecidableEq V]
    (wt : V × Bool → V × Bool → ℚ)
    (hwt : ∀ u v : V × Bool, GaugePaths.gaugeAdj u v → wt (flipVertex v) (flipVertex u) = wt u v) :
    ∀ (n : ℕ) {v : V × Bool} (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      w.length ≤ n → 1 ≤ w.length →
      ∃ (u : V × Bool) (w' : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u u),
        2 ≤ w'.length ∧ Even w'.length ∧ IsSimpleClosedWalk w' ∧ IsNonCrossing w' ∧
        w'.length ≤ w.length ∧
        -w.weight wt / (w.length : ℚ) ≤ -w'.weight wt / (w'.length : ℚ)
  | 0, _, w, hle, hpos => by omega
  | n + 1, v, w, hle, hpos => by
    have hstep :
        ∀ {u₁ u₂ : V × Bool}
          (w₁ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₁ u₁)
          (w₂ : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u₂ u₂),
          1 ≤ w₁.length → 1 ≤ w₂.length →
          w₁.length + w₂.length = w.length →
          w₁.weight wt + w₂.weight wt = w.weight wt →
          ∃ (u : V × Bool) (w' : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) u u),
            2 ≤ w'.length ∧ Even w'.length ∧ IsSimpleClosedWalk w' ∧ IsNonCrossing w' ∧
            w'.length ≤ w.length ∧
            -w.weight wt / (w.length : ℚ) ≤ -w'.weight wt / (w'.length : ℚ) := by
      intro u₁ u₂ w₁ w₂ h1pos h2pos hsumlen hsumwt
      have h1lt : w₁.length ≤ n := by omega
      have h2lt : w₂.length ≤ n := by omega
      have hratio :
          -w.weight wt / (w.length : ℚ) ≤ -w₁.weight wt / (w₁.length : ℚ) ∨
          -w.weight wt / (w.length : ℚ) ≤ -w₂.weight wt / (w₂.length : ℚ) := by
        by_contra hboth
        push_neg at hboth
        rcases hboth with ⟨h1, h2⟩
        have hl1 : (0 : ℚ) < (w₁.length : ℚ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1pos
        have hl2 : (0 : ℚ) < (w₂.length : ℚ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h2pos
        have hl : (0 : ℚ) < (w.length : ℚ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
        have hm1 : -w₁.weight wt < -w.weight wt / (w.length : ℚ) * (w₁.length : ℚ) :=
          (div_lt_iff₀ hl1).mp h1
        have hm2 : -w₂.weight wt < -w.weight wt / (w.length : ℚ) * (w₂.length : ℚ) :=
          (div_lt_iff₀ hl2).mp h2
        have hlenq : (w₁.length : ℚ) + (w₂.length : ℚ) = (w.length : ℚ) := by
          exact_mod_cast hsumlen
        have hmul :
            -w.weight wt / (w.length : ℚ) * ((w₁.length : ℚ) + (w₂.length : ℚ)) =
              -w.weight wt := by
          rw [hlenq]
          exact div_mul_cancel₀ _ (ne_of_gt hl)
        linarith
      rcases hratio with h1 | h2
      · rcases exists_simple_nonCrossing_ratio_ge wt hwt n w₁ h1lt h1pos with
          ⟨u, w', h2le, heven, hsimp, hnc, hle', hrat'⟩
        exact ⟨u, w', h2le, heven, hsimp, hnc, by omega, le_trans h1 hrat'⟩
      · rcases exists_simple_nonCrossing_ratio_ge wt hwt n w₂ h2lt h2pos with
          ⟨u, w', h2le, heven, hsimp, hnc, hle', hrat'⟩
        exact ⟨u, w', h2le, heven, hsimp, hnc, by omega, le_trans h2 hrat'⟩
    by_cases hsimple : IsSimpleClosedWalk w
    · by_cases hnc : IsNonCrossing w
      · exact ⟨v, w, closed_walk_two_le_length w hpos, closed_walk_even_length w,
          hsimple, hnc, le_rfl, le_rfl⟩
      · rcases split_of_not_nonCrossing wt hwt w hsimple hnc with
          ⟨u₁, u₂, w₁, w₂, h1pos, h2pos, hsumlen, hsumwt⟩
        exact hstep w₁ w₂ h1pos h2pos hsumlen hsumwt
    · rcases split_closed_walk_of_not_simple wt w hsimple with
        ⟨x, w₁, w₂, h1pos, h2pos, hsumlen, hsumwt⟩
      exact hstep w₁ w₂ h1pos h2pos hsumlen hsumwt

private theorem cyclic_snd_parity {m : ℕ} (hm : 0 < m) (f : Fin m → V × Bool)
    (hadj : ∀ t : Fin m, GaugePaths.gaugeAdj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩)) :
    ∀ (t : ℕ) (ht : t < m),
      (f ⟨t, ht⟩).2 = if Even t then (f ⟨0, hm⟩).2 else !(f ⟨0, hm⟩).2 := by
  intro t
  induction t with
  | zero =>
    intro ht
    simp
  | succ t ih =>
    intro ht
    have ht' : t < m := by omega
    have hstep := (hadj ⟨t, ht'⟩).2
    have hmod : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt ht
    have hne : (f ⟨t, ht'⟩).2 ≠ (f ⟨t + 1, ht⟩).2 := by
      simpa [hmod] using hstep
    have hprev := ih ht'
    simp only [Nat.even_add_one]
    by_cases he : Even t
    · simp only [he, ↓reduceIte, not_true_eq_false] at hprev ⊢
      cases h0 : (f ⟨0, hm⟩).2 <;> cases h1 : (f ⟨t + 1, ht⟩).2 <;> simp_all
    · simp only [he, ↓reduceIte, not_false_eq_true] at hprev ⊢
      cases h0 : (f ⟨0, hm⟩).2 <;> cases h1 : (f ⟨t + 1, ht⟩).2 <;> simp_all

private theorem cyclic_innermost_two_singletons {m : ℕ} (hm : 0 < m) (f : Fin m → V × Bool)
    (hinj : Function.Injective f)
    (hadj : ∀ t : Fin m, GaugePaths.gaugeAdj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩))
    (hnc : ∀ i j k l : Fin m, i.val < j.val → j.val < k.val → k.val < l.val →
      (f i).1 = (f k).1 → (f j).1 ≠ (f l).1) :
    ∀ (d : ℕ) (a b : Fin m), b.val - a.val ≤ d → a.val < b.val → (f a).1 = (f b).1 →
      ∃ t₁ t₂ : Fin m,
        a.val < t₁.val ∧ t₁.val < t₂.val ∧ t₂.val < b.val ∧
        (f t₁).1 ≠ (f t₂).1 ∧
        (∀ s : Fin m, (f s).1 = (f t₁).1 → s = t₁) ∧
        (∀ s : Fin m, (f s).1 = (f t₂).1 → s = t₂)
  | 0, a, b, hd, hab, _ => by omega
  | d + 1, a, b, hd, hab, hfab => by
    by_cases hinner : ∃ a' b' : Fin m, a.val < a'.val ∧ a'.val < b'.val ∧ b'.val < b.val ∧
        (f a').1 = (f b').1
    · rcases hinner with ⟨a', b', ha', hab', hb', hfab'⟩
      rcases cyclic_innermost_two_singletons hm f hinj hadj hnc d a' b' (by omega) hab' hfab' with
        ⟨t₁, t₂, ht1, ht12, ht2, hne, hs1, hs2⟩
      exact ⟨t₁, t₂, by omega, ht12, by omega, hne, hs1, hs2⟩
    · push_neg at hinner
      have hsnd_ne : (f a).2 ≠ (f b).2 := by
        intro heq
        have hfeq : f a = f b := Prod.ext hfab heq
        have := hinj hfeq
        omega
      have hodd : ¬ (Even a.val ↔ Even b.val) := by
        have ha_p := cyclic_snd_parity hm f hadj a.val a.isLt
        have hb_p := cyclic_snd_parity hm f hadj b.val b.isLt
        intro hiff
        apply hsnd_ne
        rw [ha_p, hb_p]
        by_cases he : Even a.val
        · have hb : Even b.val := hiff.mp he
          simp [he, hb]
        · have hb : ¬ Even b.val := fun hb => he (hiff.mpr hb)
          simp [he, hb]
      have hne_succ : b.val ≠ a.val + 1 := by
        intro hsucc
        have hadj_a := (hadj a).1
        have hmod : (a.val + 1) % m = b.val := by
          rw [← hsucc]
          exact Nat.mod_eq_of_lt (by omega)
        have hb_eq : (⟨(a.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = b := Fin.ext hmod
        rw [hb_eq] at hadj_a
        exact hadj_a hfab
      have hgap : a.val + 3 ≤ b.val := by
        by_contra hlt
        have hcases : b.val = a.val + 1 ∨ b.val = a.val + 2 := by omega
        rcases hcases with h1 | h2
        · exact hne_succ h1
        · apply hodd
          rw [h2]
          simp [Nat.even_add]
      let t₁ : Fin m := ⟨a.val + 1, by omega⟩
      let t₂ : Fin m := ⟨a.val + 2, by omega⟩
      have hsing : ∀ (t : Fin m), a.val < t.val → t.val < b.val →
          ∀ s : Fin m, (f s).1 = (f t).1 → s = t := by
        intro t hat htb s hst
        by_contra hne
        have hlt_or_gt : s.val < t.val ∨ t.val < s.val := by omega
        rcases hlt_or_gt with hst_lt | hts_lt
        · by_cases hsa : s.val < a.val
          · exact hnc s a t b hsa hat htb hst hfab
          · by_cases hsaeq : s.val = a.val
            · have hs_eq : s = a := Fin.ext hsaeq
              have hta_fst : (f t).1 = (f a).1 := by rw [← hs_eq, hst]
              have hne_ta : (f t).2 ≠ (f a).2 := by
                intro heq
                have : t = a := hinj (Prod.ext hta_fst heq)
                omega
              have hne_tb : (f t).2 ≠ (f b).2 := by
                intro heq
                have : t = b := hinj (Prod.ext (hta_fst.trans hfab) heq)
                omega
              cases hta : (f t).2 <;> cases ha' : (f a).2 <;> cases hb' : (f b).2 <;> simp_all
            · exact hinner s t (by omega) hst_lt htb hst
        · by_cases hsb : b.val < s.val
          · exact hnc a t b s hat htb hsb hfab hst.symm
          · by_cases hsbeq : s.val = b.val
            · have hs_eq : s = b := Fin.ext hsbeq
              have htb_fst : (f t).1 = (f b).1 := by rw [← hs_eq, hst]
              have hne_ta : (f t).2 ≠ (f a).2 := by
                intro heq
                have : t = a := hinj (Prod.ext (htb_fst.trans hfab.symm) heq)
                omega
              have hne_tb : (f t).2 ≠ (f b).2 := by
                intro heq
                have : t = b := hinj (Prod.ext htb_fst heq)
                omega
              cases hta : (f t).2 <;> cases ha' : (f a).2 <;> cases hb' : (f b).2 <;> simp_all
            · exact hinner t s hat hts_lt (by omega) hst.symm
      refine ⟨t₁, t₂, by simp [t₁], by simp [t₁, t₂], by simp [t₂]; omega, ?_,
        hsing t₁ (by simp [t₁]) (by simp [t₁]; omega),
        hsing t₂ (by simp [t₂]) (by simp [t₂]; omega)⟩
      exact hinner t₁ t₂ (by simp [t₁]) (by simp [t₁, t₂]) (by simp [t₂]; omega)

private theorem cyclic_four_singletons [Fintype V] [DecidableEq V] {m : ℕ} (hm : 0 < m)
    (f : Fin m → V × Bool) (hinj : Function.Injective f)
    (hadj : ∀ t : Fin m, GaugePaths.gaugeAdj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩))
    (hnc : ∀ i j k l : Fin m, i.val < j.val → j.val < k.val → k.val < l.val →
      (f i).1 = (f k).1 → (f j).1 ≠ (f l).1)
    {a b : Fin m} (hab : a.val < b.val) (hfab : (f a).1 = (f b).1) :
    4 ≤ (Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun t : Fin m => (f t).1 = v)).card = 1)).card := by
  rcases cyclic_innermost_two_singletons hm f hinj hadj hnc (b.val - a.val) a b le_rfl hab hfab with
    ⟨t₁, t₂, ht1a, ht12, ht2b, ht12ne, ht1s, ht2s⟩
  let rot : Fin m → Fin m := fun t => ⟨(t.val + b.val) % m, Nat.mod_lt _ hm⟩
  have hrot_inj : Function.Injective rot := by
    intro x y hxy
    have hval : (x.val + b.val) % m = (y.val + b.val) % m := congrArg Fin.val hxy
    ext
    by_cases hx : x.val + b.val < m <;> by_cases hy : y.val + b.val < m
    · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval; omega
    · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy] at hval
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
  let g : Fin m → V × Bool := fun t => f (rot t)
  have hginj : Function.Injective g := hinj.comp hrot_inj
  have hgadj : ∀ t : Fin m, GaugePaths.gaugeAdj (g t) (g ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) := by
    intro t
    have hmod : ((t.val + 1) % m + b.val) % m = ((t.val + b.val) % m + 1) % m := by
      rw [Nat.mod_add_mod, Nat.add_right_comm, ← Nat.mod_add_mod]
    have hstep := hadj (rot t)
    have hidx : rot ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩ =
        ⟨((rot t).val + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
    simpa [g, hidx] using hstep
  have hgnc : ∀ i j k l : Fin m, i.val < j.val → j.val < k.val → k.val < l.val →
      (g i).1 = (g k).1 → (g j).1 ≠ (g l).1 := by
    intro i j k l hij hjk hkl hik hjl
    have hval : ∀ x : Fin m, (rot x).val = if x.val + b.val < m then x.val + b.val else x.val + b.val - m := by
      intro x
      dsimp only [rot]
      split
      · rename_i hlt; exact Nat.mod_eq_of_lt hlt
      · rename_i hge
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hi := hval i; have hj := hval j; have hk := hval k; have hl := hval l
    by_cases h1 : l.val + b.val < m
    · have h2 : k.val + b.val < m := by omega
      have h3 : j.val + b.val < m := by omega
      have h4 : i.val + b.val < m := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte] at hi hj hk hl
      exact hnc (rot i) (rot j) (rot k) (rot l) (by omega) (by omega) (by omega) hik hjl
    · by_cases h2 : k.val + b.val < m
      · have h3 : j.val + b.val < m := by omega
        have h4 : i.val + b.val < m := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte] at hi hj hk hl
        exact hnc (rot l) (rot i) (rot j) (rot k) (by omega) (by omega) (by omega) hjl.symm hik
      · by_cases h3 : j.val + b.val < m
        · have h4 : i.val + b.val < m := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte] at hi hj hk hl
          exact hnc (rot k) (rot l) (rot i) (rot j) (by omega) (by omega) (by omega) hik.symm hjl.symm
        · by_cases h4 : i.val + b.val < m
          · simp only [h1, h2, h3, h4, ↓reduceIte] at hi hj hk hl
            exact hnc (rot j) (rot k) (rot l) (rot i) (by omega) (by omega) (by omega) hjl hik.symm
          · simp only [h1, h2, h3, h4, ↓reduceIte] at hi hj hk hl
            exact hnc (rot i) (rot j) (rot k) (rot l) (by omega) (by omega) (by omega) hik hjl
  let a0 : Fin m := ⟨0, hm⟩
  let b0 : Fin m := ⟨m - (b.val - a.val), by omega⟩
  have hrot_a0 : rot a0 = b := by
    ext; simp [rot, a0, Nat.mod_eq_of_lt b.isLt]
  have hrot_b0 : rot b0 = a := by
    ext
    dsimp only [rot, b0]
    have hsum : m - (b.val - a.val) + b.val = a.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hgab : (g a0).1 = (g b0).1 := by
    simp [g, hrot_a0, hrot_b0, hfab]
  rcases cyclic_innermost_two_singletons hm g hginj hgadj hgnc (b0.val - a0.val) a0 b0 le_rfl
      (by simp [a0, b0]; omega) hgab with
    ⟨u₁, u₂, hu1a, hu12, hu2b, hu12ne, hu1s, hu2s⟩
  let t₃ : Fin m := rot u₁
  let t₄ : Fin m := rot u₂
  have hrot_surj : Function.Surjective rot := Finite.injective_iff_surjective.mp hrot_inj
  have ht3s : ∀ s : Fin m, (f s).1 = (f t₃).1 → s = t₃ := by
    intro s hs
    rcases hrot_surj s with ⟨u, rfl⟩
    exact congrArg rot (hu1s u hs)
  have ht4s : ∀ s : Fin m, (f s).1 = (f t₄).1 → s = t₄ := by
    intro s hs
    rcases hrot_surj s with ⟨u, rfl⟩
    exact congrArg rot (hu2s u hs)
  have hout : ∀ u : Fin m, 0 < u.val → u.val < m - (b.val - a.val) →
      ¬ (a.val < (rot u).val ∧ (rot u).val < b.val) := by
    intro u hu1 hu2
    dsimp only [rot]
    by_cases hlt : u.val + b.val < m
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ht3_out := hout u₁ (by simpa [a0] using hu1a) (by simpa [b0] using (lt_trans hu12 hu2b))
  have ht4_out := hout u₂ (by simpa [a0] using (lt_trans hu1a hu12)) (by simpa [b0] using hu2b)
  have hmemS : ∀ t : Fin m, (∀ s : Fin m, (f s).1 = (f t).1 → s = t) →
      (f t).1 ∈ Finset.univ.filter (fun v : V =>
        (Finset.univ.filter (fun s : Fin m => (f s).1 = v)).card = 1) := by
    intro t ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hset : Finset.univ.filter (fun s : Fin m => (f s).1 = (f t).1) = {t} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨ht s, fun h => h ▸ rfl⟩
    rw [hset, Finset.card_singleton]
  have hne13 : (f t₁).1 ≠ (f t₃).1 := by
    intro h
    have heq : t₃ = t₁ := ht1s t₃ h.symm
    have hmem : a.val < t₃.val ∧ t₃.val < b.val := by rw [heq]; exact ⟨ht1a, lt_trans ht12 ht2b⟩
    exact ht3_out hmem
  have hne14 : (f t₁).1 ≠ (f t₄).1 := by
    intro h
    have heq : t₄ = t₁ := ht1s t₄ h.symm
    have hmem : a.val < t₄.val ∧ t₄.val < b.val := by rw [heq]; exact ⟨ht1a, lt_trans ht12 ht2b⟩
    exact ht4_out hmem
  have hne23 : (f t₂).1 ≠ (f t₃).1 := by
    intro h
    have heq : t₃ = t₂ := ht2s t₃ h.symm
    have hmem : a.val < t₃.val ∧ t₃.val < b.val := by rw [heq]; exact ⟨lt_trans ht1a ht12, ht2b⟩
    exact ht3_out hmem
  have hne24 : (f t₂).1 ≠ (f t₄).1 := by
    intro h
    have heq : t₄ = t₂ := ht2s t₄ h.symm
    have hmem : a.val < t₄.val ∧ t₄.val < b.val := by rw [heq]; exact ⟨lt_trans ht1a ht12, ht2b⟩
    exact ht4_out hmem
  have hne34 : (f t₃).1 ≠ (f t₄).1 := hu12ne
  let Q : Finset V := {(f t₁).1, (f t₂).1, (f t₃).1, (f t₄).1}
  have hQsub : Q ⊆ Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun s : Fin m => (f s).1 = v)).card = 1) := by
    intro v hv
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hmemS t₁ ht1s
    · exact hmemS t₂ ht2s
    · exact hmemS t₃ ht3s
    · exact hmemS t₄ ht4s
  have hQcard : Q.card = 4 := by
    simp [Q, ht12ne, hne13, hne14, hne23, hne24, hne34]
  calc
    4 = Q.card := hQcard.symm
    _ ≤ _ := Finset.card_le_card hQsub

/-- A simple noncrossing closed walk has length at most `max n (2n − 4)`. -/
theorem noncrossing_simple_closed_walk_length_bound [Fintype V] [DecidableEq V] {v : V × Bool}
    (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hpos : 1 ≤ w.length) (hsimple : IsSimpleClosedWalk w) (hnc : IsNonCrossing w) :
    w.length ≤ Fintype.card V ∨ w.length + 4 ≤ 2 * Fintype.card V := by
  set m := w.length
  have hm : 0 < m := by omega
  let f : Fin m → V × Bool := fun t => w.support[t.val]'(by rw [w.support_length]; omega)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (simple_closed_walk_support_inj w hsimple i.isLt j.isLt hij)
  have hadj : ∀ t : Fin m, GaugePaths.gaugeAdj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) := by
    intro t
    by_cases hlast : t.val + 1 < m
    · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt hlast
      simpa [f, hmod] using walk_support_getElem_adj w t.val t.isLt
    · have hteq : t.val + 1 = m := by omega
      have hmod : (t.val + 1) % m = 0 := by rw [hteq, Nat.mod_self]
      have hadj_last := walk_support_getElem_adj w t.val t.isLt
      have hwrap : w.support[t.val + 1]'(by rw [w.support_length]; omega) =
          w.support[0]'(by rw [w.support_length]; omega) := by
        rw [walk_support_getElem_zero]
        have := walk_support_getElem_last w
        simpa [hteq] using this
      simpa [f, hmod, hwrap] using hadj_last
  have hfnc : ∀ i j k l : Fin m, i.val < j.val → j.val < k.val → k.val < l.val →
      (f i).1 = (f k).1 → (f j).1 ≠ (f l).1 :=
    fun i j k l hij hjk hkl hik => hnc i.val j.val k.val l.val hij hjk hkl l.isLt hik
  let fib : V → Finset (Fin m) := fun x => Finset.univ.filter (fun t : Fin m => (f t).1 = x)
  have hfib_le : ∀ x : V, (fib x).card ≤ 2 := by
    intro x
    have hcard_bool : Fintype.card Bool = 2 := Fintype.card_bool
    rw [← hcard_bool]
    have hinj_snd : Set.InjOn (fun t : Fin m => (f t).2) (fib x : Set (Fin m)) := by
      intro t₁ ht₁ t₂ ht₂ hsnd
      have hx1 : (f t₁).1 = x := (Finset.mem_filter.mp ht₁).2
      have hx2 : (f t₂).1 = x := (Finset.mem_filter.mp ht₂).2
      exact hinj (Prod.ext (hx1.trans hx2.symm) hsnd)
    calc
      (fib x).card = ((fib x).image (fun t : Fin m => (f t).2)).card :=
        (Finset.card_image_of_injOn hinj_snd).symm
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card Bool := rfl
  let S₁ : Finset V := Finset.univ.filter (fun x : V => (fib x).card = 1)
  let S₂ : Finset V := Finset.univ.filter (fun x : V => (fib x).card = 2)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hS_le : S₁.card + S₂.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hsum : m = S₁.card + 2 * S₂.card := by
    have hpart : (Finset.univ : Finset (Fin m)).card =
        ∑ x : V, (fib x).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp [fib]
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hxy ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    have hcardm : (Finset.univ : Finset (Fin m)).card = m := by simp
    rw [← hcardm, hpart]
    have hsplit : ∑ x : V, (fib x).card =
        ∑ x ∈ S₁, (fib x).card + ∑ x ∈ S₂, (fib x).card := by
      have hzero : ∀ x ∈ (Finset.univ : Finset V), x ∉ S₁ ∪ S₂ → (fib x).card = 0 := by
        intro x _ hnot
        have hle := hfib_le x
        have h1 : (fib x).card ≠ 1 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have h2 : (fib x).card ≠ 2 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        omega
      rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)) hzero,
        Finset.sum_union hdisj]
    rw [hsplit]
    have h1 : ∑ x ∈ S₁, (fib x).card = S₁.card := by
      calc
        ∑ x ∈ S₁, (fib x).card = ∑ _x ∈ S₁, 1 := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = S₁.card := by simp
    have h2 : ∑ x ∈ S₂, (fib x).card = 2 * S₂.card := by
      calc
        ∑ x ∈ S₂, (fib x).card = ∑ _x ∈ S₂, 2 := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = 2 * S₂.card := by simp [mul_comm]
    rw [h1, h2]
  by_cases hS2 : S₂.card = 0
  · left
    omega
  · right
    have hS2ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
    rcases hS2ne with ⟨x, hx⟩
    have hfib2 : (fib x).card = 2 := (Finset.mem_filter.mp hx).2
    rcases Finset.card_eq_two.mp hfib2 with ⟨p, q, hpq, hset⟩
    have hp_mem : p ∈ fib x := by
      rw [hset]
      exact Finset.mem_insert_self p {q}
    have hq_mem : q ∈ fib x := by
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp : (f p).1 = x := (Finset.mem_filter.mp hp_mem).2
    have hq : (f q).1 = x := (Finset.mem_filter.mp hq_mem).2
    have hS1_ge : 4 ≤ S₁.card := by
      have hlt : p.val < q.val ∨ q.val < p.val := by
        have : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        omega
      rcases hlt with h1 | h2
      · exact cyclic_four_singletons hm f hinj hadj hfnc h1 (hp.trans hq.symm)
      · exact cyclic_four_singletons hm f hinj hadj hfnc h2 (hq.trans hp.symm)
    omega

/-- For symmetric rational data on at most `3` vertices, the optimal radius is `0`. -/
theorem optimalRadius_eq_zero_of_card_le_three [Fintype V] [DecidableEq V]
    {c : V → V → ℚ} (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hcard : Fintype.card V ≤ 3) :
    GaugeRadius.optimalRadius c = 0 := by
  by_contra hne
  have hpos : 0 < GaugeRadius.optimalRadius c :=
    lt_of_le_of_ne (GaugeRadius.optimalRadius_nonneg c) (Ne.symm hne)
  rcases GaugeRadius.exists_zero_weight_closed_walk_of_pos hpos with
    ⟨v₀, w₀, hw₀pos, hw₀len, hw₀zero⟩
  have hw₀rat :
      -w₀.weight (GaugePaths.gaugeWeight c 0) / (w₀.length : ℚ) = GaugeRadius.optimalRadius c := by
    have hl : (w₀.length : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hw₀pos)
    rw [GaugeRadius.walk_weight_gaugeWeight] at hw₀zero
    have hneg : -w₀.weight (GaugePaths.gaugeWeight c 0) =
        (w₀.length : ℚ) * GaugeRadius.optimalRadius c := by linarith
    rw [hneg, mul_div_cancel_left₀ _ hl]
  rcases exists_simple_nonCrossing_ratio_ge (GaugePaths.gaugeWeight c 0)
      (gaugeWeight_flipVertex_symm 0 hc) w₀.length w₀ le_rfl hw₀pos with
    ⟨v, w, hw2, hweven, hwsimple, hwnc, hwle, hwrat⟩
  have hwlpos : (0 : ℚ) < (w.length : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hw2
  have hbase_neg : w.weight (GaugePaths.gaugeWeight c 0) < 0 := by
    have hrat_pos : 0 < -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) :=
      lt_of_lt_of_le hpos (hw₀rat ▸ hwrat)
    have hnum : 0 < -w.weight (GaugePaths.gaugeWeight c 0) :=
      (div_pos_iff_of_pos_right hwlpos).mp hrat_pos
    linarith
  have hw4 : 4 ≤ w.length :=
    closed_walk_four_le_length_of_base_weight_ne_zero w (ne_of_lt hbase_neg)
  rcases noncrossing_simple_closed_walk_length_bound w (by omega) hwsimple hwnc with h1 | h2 <;>
    omega

/-- A simple noncrossing closed walk of length at most `2n − 4` attains the positive optimal radius for symmetric data. -/
theorem exists_simple_tight_walk_symm_of_pos [Fintype V] [DecidableEq V]
    {c : V → V → ℚ} (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hpos : 0 < GaugeRadius.optimalRadius c) :
    4 ≤ Fintype.card V ∧
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      4 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V - 4 ∧ Even w.length ∧
      IsSimpleClosedWalk w ∧ IsNonCrossing w ∧
      w.weight (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) = 0 ∧
      |w.weight (GaugePaths.gaugeWeight c 0)| / (w.length : ℚ) = GaugeRadius.optimalRadius c := by
  have hcard4 : 4 ≤ Fintype.card V := by
    by_contra hlt
    exact ne_of_gt hpos (optimalRadius_eq_zero_of_card_le_three hc (by omega))
  rcases GaugeRadius.exists_zero_weight_closed_walk_of_pos hpos with
    ⟨v₀, w₀, hw₀pos, hw₀len, hw₀zero⟩
  have hw₀rat :
      -w₀.weight (GaugePaths.gaugeWeight c 0) / (w₀.length : ℚ) = GaugeRadius.optimalRadius c := by
    have hl : (w₀.length : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hw₀pos)
    rw [GaugeRadius.walk_weight_gaugeWeight] at hw₀zero
    have hneg : -w₀.weight (GaugePaths.gaugeWeight c 0) =
        (w₀.length : ℚ) * GaugeRadius.optimalRadius c := by linarith
    rw [hneg, mul_div_cancel_left₀ _ hl]
  rcases exists_simple_nonCrossing_ratio_ge (GaugePaths.gaugeWeight c 0)
      (gaugeWeight_flipVertex_symm 0 hc) w₀.length w₀ le_rfl hw₀pos with
    ⟨v, w, hw2, hweven, hwsimple, hwnc, hwle, hwrat⟩
  have hwlen2n : w.length ≤ 2 * Fintype.card V := le_trans hwle hw₀len
  have heq :
      -w.weight (GaugePaths.gaugeWeight c 0) / (w.length : ℚ) = GaugeRadius.optimalRadius c :=
    le_antisymm (GaugeRadius.walk_ratio_le_optimalRadius c w (by omega) hwlen2n)
      (hw₀rat ▸ hwrat)
  have hwlpos : (0 : ℚ) < (w.length : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hw2
  have hbase_neg : w.weight (GaugePaths.gaugeWeight c 0) < 0 := by
    have hnum : 0 < -w.weight (GaugePaths.gaugeWeight c 0) :=
      (div_pos_iff_of_pos_right hwlpos).mp (heq.symm ▸ hpos)
    linarith
  have hw4 : 4 ≤ w.length :=
    closed_walk_four_le_length_of_base_weight_ne_zero w (ne_of_lt hbase_neg)
  have hw_short : w.length ≤ 2 * Fintype.card V - 4 := by
    rcases noncrossing_simple_closed_walk_length_bound w (by omega) hwsimple hwnc with h1 | h2 <;>
      omega
  have hzero : w.weight (GaugePaths.gaugeWeight c (GaugeRadius.optimalRadius c)) = 0 := by
    rw [GaugeRadius.walk_weight_gaugeWeight, ← heq, mul_div_cancel₀ _ (ne_of_gt hwlpos)]
    ring
  have habs :
      |w.weight (GaugePaths.gaugeWeight c 0)| / (w.length : ℚ) = GaugeRadius.optimalRadius c := by
    rw [abs_of_neg hbase_neg, heq]
  exact ⟨hcard4, v, w, hw4, hw_short, hweven, hwsimple, hwnc, hzero, habs⟩

/-- For symmetric integer tables with `n ≥ 4`, the reduced denominator of the optimal radius is at most `2n − 4`. -/
theorem int_optimalRadius_den_le_symm [Fintype V] [DecidableEq V]
    {c : V → V → ℤ} (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hcard : 4 ≤ Fintype.card V) :
    (GaugeRadius.optimalRadius (fun i j => (c i j : ℚ))).den ≤ 2 * Fintype.card V - 4 := by
  have hcQ : ∀ i j : V, i ≠ j → (c i j : ℚ) = (c j i : ℚ) := fun i j hij => by
    exact_mod_cast hc i j hij
  rcases eq_or_lt_of_le (GaugeRadius.optimalRadius_nonneg (fun i j => (c i j : ℚ))) with hzero | hpos
  · rw [← hzero]
    simpa using (by omega : 1 ≤ 2 * Fintype.card V - 4)
  · rcases exists_simple_tight_walk_symm_of_pos hcQ hpos with
      ⟨_, _, w, hw4, hwshort, _, _, _, hzero', _⟩
    have hwlne : (w.length : ℚ) ≠ 0 := by exact_mod_cast (by omega : w.length ≠ 0)
    have hrat :
        GaugeRadius.optimalRadius (fun i j => (c i j : ℚ)) =
          ((-w.weight (GaugePaths.gaugeWeight c 0) : ℤ) : ℚ) / (w.length : ℚ) := by
      rw [GaugeRadius.walk_weight_gaugeWeight, walk_weight_gaugeWeight_zero_int] at hzero'
      have hmul : (w.length : ℚ) * GaugeRadius.optimalRadius (fun i j => (c i j : ℚ)) =
          ((-w.weight (GaugePaths.gaugeWeight c 0) : ℤ) : ℚ) := by
        push_cast
        linarith
      exact eq_div_of_mul_eq hwlne (by linarith)
    rw [hrat]
    exact le_trans (Nat.le_of_dvd (by omega)
      (rat_den_dvd_of_int_div (-w.weight (GaugePaths.gaugeWeight c 0)) (by omega))) hwshort

/-- For `n ≥ 4`, a short negative walk detects infeasible symmetric rational intervals.
It suffices to test simple noncrossing closed walks of length at most `2n − 4`. -/
theorem interval_exists_rat_iff_no_short_simple_negative_walk_symm [Fintype V] [DecidableEq V]
    {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i)
    (hcard : 4 ≤ Fintype.card V) :
    (∃ p : V → ℚ, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          2 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V - 4 ∧ Even w.length ∧
          IsSimpleClosedWalk w ∧ IsNonCrossing w ∧
          w.weight (GaugeIntervals.intervalWeight l u) < 0 := by
  rw [GaugeIntervals.exists_rat_iff_no_negative_walk hl hu]
  constructor
  · intro hno ⟨v, w, hw2, hwlen, _, _, _, hwneg⟩
    exact hno ⟨v, w, by omega, by omega, hwneg⟩
  · intro hno ⟨v₀, w₀, hw₀pos, _, hw₀neg⟩
    rcases exists_simple_nonCrossing_ratio_ge (GaugeIntervals.intervalWeight l u)
        (intervalWeight_flipVertex_symm hl hu) w₀.length w₀ le_rfl hw₀pos with
      ⟨v, w, hw2, hweven, hwsimple, hwnc, _, hwrat⟩
    have hl0 : (0 : ℚ) < (w₀.length : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hw₀pos
    have hlw : (0 : ℚ) < (w.length : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hw2
    have hrat_pos : 0 < -w.weight (GaugeIntervals.intervalWeight l u) / (w.length : ℚ) :=
      lt_of_lt_of_le (div_pos (neg_pos.mpr hw₀neg) hl0) hwrat
    have hwneg : w.weight (GaugeIntervals.intervalWeight l u) < 0 := by
      have hnum : 0 < -w.weight (GaugeIntervals.intervalWeight l u) :=
        (div_pos_iff_of_pos_right hlw).mp hrat_pos
      linarith
    have hwshort : w.length ≤ 2 * Fintype.card V - 4 := by
      rcases noncrossing_simple_closed_walk_length_bound w (by omega) hwsimple hwnc with h1 | h2 <;>
        omega
    exact hno ⟨v, w, hw2, hwshort, hweven, hwsimple, hwnc, hwneg⟩

/-- For `n ≥ 4`, a short negative walk detects infeasible symmetric real intervals.
It suffices to test simple noncrossing closed walks of length at most `2n − 4`. -/
theorem interval_exists_real_iff_no_short_simple_negative_walk_symm [Fintype V] [DecidableEq V]
    {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i)
    (hcard : 4 ≤ Fintype.card V) :
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j → (l i j : ℝ) ≤ p i + p j ∧ p i + p j ≤ (u i j : ℝ)) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          2 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V - 4 ∧ Even w.length ∧
          IsSimpleClosedWalk w ∧ IsNonCrossing w ∧
          w.weight (GaugeIntervals.intervalWeight l u) < 0 :=
  (GaugeIntervals.exists_rat_iff_exists_real hl hu).symm.trans
    (interval_exists_rat_iff_no_short_simple_negative_walk_symm hl hu hcard)

end SymmetricObstruction

section SharpFamilies

private theorem rat_den_div_of_coprime {k m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime k m) :
    (((k : ℚ) / (m : ℚ)).den) = m := by
  have hdvd1 : (((k : ℚ) / (m : ℚ)).den) ∣ m :=
    rat_den_dvd_of_int_div (k : ℤ) hm
  set q : ℚ := (k : ℚ) / (m : ℚ)
  have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hmulQ : q * (m : ℚ) = (k : ℚ) := div_mul_cancel₀ (k : ℚ) hmne
  have hqnum : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have heqQ : (q.num : ℚ) * (m : ℚ) = (k : ℚ) * (q.den : ℚ) := by
    calc
      (q.num : ℚ) * (m : ℚ) = (q * (q.den : ℚ)) * (m : ℚ) := by rw [hqnum]
      _ = (q * (m : ℚ)) * (q.den : ℚ) := by ring
      _ = (k : ℚ) * (q.den : ℚ) := by rw [hmulQ]
  have heqZ : q.num * (m : ℤ) = (k : ℤ) * (q.den : ℤ) := by exact_mod_cast heqQ
  have hdvdZ : (m : ℤ) ∣ (k : ℤ) * (q.den : ℤ) := ⟨q.num, by linarith⟩
  have hdvdN : m ∣ k * q.den := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_mul] using hnat
  have hdvd2 : m ∣ q.den := hcop.symm.dvd_of_dvd_mul_left hdvdN
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Symmetric integer table on `Fin 4` with a single unit off-diagonal edge `(0, 1)`. -/
def ex4UnitEdge (i j : Fin 4) : ℤ :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 else 0

theorem ex4UnitEdge_symm : ∀ i j : Fin 4, ex4UnitEdge i j = ex4UnitEdge j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The unit-edge table on `Fin 4` has optimal radius `1 / 4` and reduced denominator `4`. -/
theorem ex4UnitEdge_optimalRadius :
    GaugeRadius.optimalRadius (fun i j => (ex4UnitEdge i j : ℚ)) = 1 / 4 ∧
    (GaugeRadius.optimalRadius (fun i j => (ex4UnitEdge i j : ℚ))).den = 4 := by
  have hopt : GaugeRadius.optimalRadius (fun i j => (ex4UnitEdge i j : ℚ)) = 1 / 4 := by
    apply le_antisymm
    · have hex : ∃ p : Fin 4 → ℚ, ∀ i j : Fin 4, i ≠ j →
          |(ex4UnitEdge i j : ℚ) - p i - p j| ≤ 1 / 4 := by
        refine ⟨fun i => if i.val < 2 then 3 / 8 else -1 / 8, ?_⟩
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [ex4UnitEdge, abs_le] <;> norm_num
      exact (GaugeRadius.exists_rat_iff_optimalRadius_le
        (fun i j _ => by exact_mod_cast ex4UnitEdge_symm i j) (by norm_num)).mp hex
    · have hwt :
          GaugePaths.ex4NegativeWalk.weight
            (GaugePaths.gaugeWeight (fun i j => (ex4UnitEdge i j : ℚ)) 0) = -1 := by
        have hv3 : (3 : Fin 4).val = 3 := rfl
        simp only [GaugePaths.ex4NegativeWalk, PotentialPaths.Walk.weight, GaugePaths.gaugeWeight,
          ex4UnitEdge, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
        norm_num
      have hbound :=
        GaugeRadius.walk_ratio_le_optimalRadius (fun i j => (ex4UnitEdge i j : ℚ))
          GaugePaths.ex4NegativeWalk (by decide) (by decide)
      have hlen : GaugePaths.ex4NegativeWalk.length = 4 := rfl
      rw [hlen, hwt] at hbound
      norm_num at hbound
      exact hbound
  refine ⟨hopt, ?_⟩
  rw [hopt]
  norm_num

/-- Target optimal radius `(2n - 5) / (2n - 4)` of the symmetric barbell family. -/
def barbellRadius (n : ℕ) : ℚ :=
  ((2 * n - 5 : ℕ) : ℚ) / ((2 * n - 4 : ℕ) : ℚ)

/-- Vertex potential for the symmetric barbell family on `Fin n`. -/
def barbellPot (n : ℕ) (i : Fin n) : ℚ :=
  let r := barbellRadius n
  let p2 := (3 * r - ((2 * n - 5 : ℕ) : ℚ)) / 2
  if i.val < 2 then
    r - p2
  else if i.val ≤ n - 3 then
    ((-1 : ℚ) ^ (i.val - 2)) * (p2 + ((i.val - 2 : ℕ) : ℚ) * r)
  else
    -((-1 : ℚ) ^ (n - 5)) * r -
      ((-1 : ℚ) ^ (n - 5)) * (p2 + ((n - 5 : ℕ) : ℚ) * r)

/-- Edge relation of the two-triangle barbell graph on `Fin n`. -/
def IsBarbellEdge (n : ℕ) (i j : Fin n) : Prop :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
  (2 ≤ a ∧ a + 1 = b ∧ b ≤ n - 3) ∨
  (a = n - 3 ∧ b = n - 2) ∨ (a = n - 3 ∧ b = n - 1) ∨ (a = n - 2 ∧ b = n - 1)

instance instDecidableIsBarbellEdge (n : ℕ) (i j : Fin n) : Decidable (IsBarbellEdge n i j) := by
  unfold IsBarbellEdge
  infer_instance

/-- Symmetric integer table on `Fin n` built around the barbell walk of length `2n - 4`. -/
def barbellTable (n : ℕ) (i j : Fin n) : ℤ :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then
    ((2 * n - 5 : ℕ) : ℤ)
  else if IsBarbellEdge n i j then
    0
  else
    round (barbellPot n i + barbellPot n j)

theorem barbellTable_symm (n : ℕ) : ∀ i j : Fin n, barbellTable n i j = barbellTable n j i := by
  intro i j
  have hedge : IsBarbellEdge n i j ↔ IsBarbellEdge n j i := by
    unfold IsBarbellEdge
    rw [min_comm, max_comm]
  unfold barbellTable
  have h01 : ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) ↔
      ((j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 0)) := by tauto
  by_cases h1 : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)
  · simp [h1, h01.mp h1]
  · have h1' : ¬ ((j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 0)) := fun h => h1 (h01.mpr h)
    by_cases h2 : IsBarbellEdge n i j
    · simp [h1, h1', h2, hedge.mp h2]
    · have h2' : ¬ IsBarbellEdge n j i := fun h => h2 (hedge.mpr h)
      simp [h1, h1', h2, h2', add_comm]

private theorem barbellRadius_nonneg (n : ℕ) : 0 ≤ barbellRadius n := by
  unfold barbellRadius
  positivity

private theorem half_le_barbellRadius {n : ℕ} (hn : 5 ≤ n) : (1 : ℚ) / 2 ≤ barbellRadius n := by
  unfold barbellRadius
  have hden : (0 : ℚ) < ((2 * n - 4 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * n - 4)
  rw [div_le_div_iff₀ (by norm_num) hden]
  have hcast : ((2 * n - 4 : ℕ) : ℚ) ≤ 2 * ((2 * n - 5 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 2 * n - 4 ≤ 2 * (2 * n - 5))
  linarith

private theorem barbellRadius_mul_len {n : ℕ} (hn : 5 ≤ n) :
    ((2 * n - 4 : ℕ) : ℚ) * barbellRadius n = ((2 * n - 5 : ℕ) : ℚ) := by
  unfold barbellRadius
  have hden : ((2 * n - 4 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * n - 4 ≠ 0)
  exact mul_div_cancel₀ _ hden

private theorem barbellTable_pot_bound {n : ℕ} (hn : 5 ≤ n) :
    ∀ i j : Fin n, i ≠ j →
      |(barbellTable n i j : ℚ) - barbellPot n i - barbellPot n j| ≤ barbellRadius n := by
  have hr0 : 0 ≤ barbellRadius n := barbellRadius_nonneg n
  have hhalf : (1 : ℚ) / 2 ≤ barbellRadius n := half_le_barbellRadius hn
  have hmul : ((2 * n - 4 : ℕ) : ℚ) * barbellRadius n = ((2 * n - 5 : ℕ) : ℚ) :=
    barbellRadius_mul_len hn
  have hord : ∀ i j : Fin n, i.val < j.val →
      |(barbellTable n i j : ℚ) - barbellPot n i - barbellPot n j| ≤ barbellRadius n := by
    intro i j hij
    have hmin : min i.val j.val = i.val := min_eq_left (le_of_lt hij)
    have hmax : max i.val j.val = j.val := max_eq_right (le_of_lt hij)
    by_cases h01 : i.val = 0 ∧ j.val = 1
    · rcases h01 with ⟨hi0, hj1⟩
      have htab : (barbellTable n i j : ℚ) = ((2 * n - 5 : ℕ) : ℚ) := by
        simp [barbellTable, hi0, hj1]
      have hpi : barbellPot n i = barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 := by
        simp [barbellPot, hi0]
      have hpj : barbellPot n j = barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 := by
        simp [barbellPot, hj1]
      rw [htab, hpi, hpj]
      have heq :
          ((2 * n - 5 : ℕ) : ℚ) -
            (barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2) -
            (barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2) =
            barbellRadius n := by ring
      rw [heq, abs_of_nonneg hr0]
    · have hnot01 : ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) := by omega
      by_cases hedge : IsBarbellEdge n i j
      · have htab : (barbellTable n i j : ℚ) = 0 := by
          simp [barbellTable, hnot01, hedge]
        rw [htab]
        have hedge' :
            (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) ∨
            (2 ≤ i.val ∧ i.val + 1 = j.val ∧ j.val ≤ n - 3) ∨
            (i.val = n - 3 ∧ j.val = n - 2) ∨ (i.val = n - 3 ∧ j.val = n - 1) ∨
            (i.val = n - 2 ∧ j.val = n - 1) := by
          unfold IsBarbellEdge at hedge
          rw [hmin, hmax] at hedge
          rcases hedge with h | h
          · exact False.elim (h01 h)
          · exact h
        rcases hedge' with ⟨hi0, hj2⟩ | ⟨hi1, hj2⟩ | ⟨hi2, hstep, hjle⟩ |
          ⟨hi3, hj2⟩ | ⟨hi3, hj1⟩ | ⟨hi2, hj1⟩
        · have hpi : barbellPot n i = barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 := by
            simp [barbellPot, hi0]
          have hpj : barbellPot n j = (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 := by
            have hle : 2 ≤ n - 3 := by omega
            simp [barbellPot, hj2, hle]
          rw [hpi, hpj]
          have heq : 0 - (barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2) -
              (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 = -barbellRadius n := by ring
          rw [heq, abs_neg, abs_of_nonneg hr0]
        · have hpi : barbellPot n i = barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 := by
            simp [barbellPot, hi1]
          have hpj : barbellPot n j = (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 := by
            have hle : 2 ≤ n - 3 := by omega
            simp [barbellPot, hj2, hle]
          rw [hpi, hpj]
          have heq : 0 - (barbellRadius n - (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2) -
              (3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 = -barbellRadius n := by ring
          rw [heq, abs_neg, abs_of_nonneg hr0]
        · have hi_ge : ¬ i.val < 2 := by omega
          have hi_le : i.val ≤ n - 3 := by omega
          have hj_ge : ¬ j.val < 2 := by omega
          have hj_sub : j.val - 2 = (i.val - 2) + 1 := by omega
          have hpi : barbellPot n i =
              ((-1 : ℚ) ^ (i.val - 2)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((i.val - 2 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hi_ge, hi_le]
          have hpj : barbellPot n j =
              ((-1 : ℚ) ^ ((i.val - 2) + 1)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + (((i.val - 2) + 1 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hj_ge, hjle, hj_sub]
          rw [hpi, hpj, pow_succ]
          push_cast
          have heq :
              0 - (-1 : ℚ) ^ (i.val - 2) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((i.val - 2 : ℕ) : ℚ) * barbellRadius n) -
              (-1 : ℚ) ^ (i.val - 2) * (-1) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + (((i.val - 2 : ℕ) : ℚ) + 1) * barbellRadius n) =
              (-1 : ℚ) ^ (i.val - 2) * barbellRadius n := by ring
          rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hr0]
        · have hi_ge : ¬ i.val < 2 := by omega
          have hi_le : i.val ≤ n - 3 := by omega
          have hi_sub : i.val - 2 = n - 5 := by omega
          have hj_ge : ¬ j.val < 2 := by omega
          have hj_gt : ¬ j.val ≤ n - 3 := by omega
          have hpi : barbellPot n i =
              ((-1 : ℚ) ^ (n - 5)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hi_ge, hi_le, hi_sub]
          have hpj : barbellPot n j =
              -((-1 : ℚ) ^ (n - 5)) * barbellRadius n -
              ((-1 : ℚ) ^ (n - 5)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hj_ge, hj_gt]
          rw [hpi, hpj]
          have heq :
              0 - (-1 : ℚ) ^ (n - 5) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) -
              (-(-1 : ℚ) ^ (n - 5) * barbellRadius n -
                (-1 : ℚ) ^ (n - 5) *
                  ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n)) =
              (-1 : ℚ) ^ (n - 5) * barbellRadius n := by ring
          rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hr0]
        · have hi_ge : ¬ i.val < 2 := by omega
          have hi_le : i.val ≤ n - 3 := by omega
          have hi_sub : i.val - 2 = n - 5 := by omega
          have hj_ge : ¬ j.val < 2 := by omega
          have hj_gt : ¬ j.val ≤ n - 3 := by omega
          have hpi : barbellPot n i =
              ((-1 : ℚ) ^ (n - 5)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hi_ge, hi_le, hi_sub]
          have hpj : barbellPot n j =
              -((-1 : ℚ) ^ (n - 5)) * barbellRadius n -
              ((-1 : ℚ) ^ (n - 5)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hj_ge, hj_gt]
          rw [hpi, hpj]
          have heq :
              0 - (-1 : ℚ) ^ (n - 5) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) -
              (-(-1 : ℚ) ^ (n - 5) * barbellRadius n -
                (-1 : ℚ) ^ (n - 5) *
                  ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n)) =
              (-1 : ℚ) ^ (n - 5) * barbellRadius n := by ring
          rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hr0]
        · have hi_ge : ¬ i.val < 2 := by omega
          have hi_gt : ¬ i.val ≤ n - 3 := by omega
          have hj_ge : ¬ j.val < 2 := by omega
          have hj_gt : ¬ j.val ≤ n - 3 := by omega
          have hpi : barbellPot n i =
              -((-1 : ℚ) ^ (n - 5)) * barbellRadius n -
              ((-1 : ℚ) ^ (n - 5)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hi_ge, hi_gt]
          have hpj : barbellPot n j =
              -((-1 : ℚ) ^ (n - 5)) * barbellRadius n -
              ((-1 : ℚ) ^ (n - 5)) *
                ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) := by
            simp [barbellPot, hj_ge, hj_gt]
          rw [hpi, hpj]
          have hn5 : ((2 * n - 4 : ℕ) : ℚ) = 2 * ((n - 5 : ℕ) : ℚ) + 6 := by
            exact_mod_cast (by omega : 2 * n - 4 = 2 * (n - 5) + 6)
          have hinner :
              2 * ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n) =
                -3 * barbellRadius n := by
            rw [← hmul, hn5]
            ring
          have heq :
              0 - (-(-1 : ℚ) ^ (n - 5) * barbellRadius n -
                (-1 : ℚ) ^ (n - 5) *
                  ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n)) -
              (-(-1 : ℚ) ^ (n - 5) * barbellRadius n -
                (-1 : ℚ) ^ (n - 5) *
                  ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n)) =
              -((-1 : ℚ) ^ (n - 5)) * barbellRadius n := by
            have : 0 - (-(-1 : ℚ) ^ (n - 5) * barbellRadius n -
                (-1 : ℚ) ^ (n - 5) *
                  ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n)) -
              (-(-1 : ℚ) ^ (n - 5) * barbellRadius n -
                (-1 : ℚ) ^ (n - 5) *
                  ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n)) =
              (-1 : ℚ) ^ (n - 5) * (2 * barbellRadius n +
                2 * ((3 * barbellRadius n - ((2 * n - 5 : ℕ) : ℚ)) / 2 + ((n - 5 : ℕ) : ℚ) * barbellRadius n)) := by
              ring
            rw [this, hinner]
            ring
          rw [heq, neg_mul, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg hr0]
      · have htab : (barbellTable n i j : ℚ) = (round (barbellPot n i + barbellPot n j) : ℚ) := by
          simp [barbellTable, hnot01, hedge]
        rw [htab]
        have hsub : (round (barbellPot n i + barbellPot n j) : ℚ) - barbellPot n i - barbellPot n j =
            -((barbellPot n i + barbellPot n j) - (round (barbellPot n i + barbellPot n j) : ℚ)) := by
          ring
        rw [hsub, abs_neg]
        exact le_trans (abs_sub_round (barbellPot n i + barbellPot n j)) hhalf
  intro i j hij
  have hlt : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  rcases hlt with h1 | h2
  · exact hord i j h1
  · rw [barbellTable_symm n i j]
    have heq : (barbellTable n j i : ℚ) - barbellPot n i - barbellPot n j =
        (barbellTable n j i : ℚ) - barbellPot n j - barbellPot n i := by ring
    rw [heq]
    exact hord j i h2

private def barbellBridgeFwd (n : ℕ) (hn : 5 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n - 5),
      PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n))
        ((⟨2, by omega⟩ : Fin n), true) ((⟨2 + k, by omega⟩ : Fin n), decide (Even k))
  | 0, _ => .nil ((⟨2, by omega⟩ : Fin n), true)
  | k + 1, hk =>
    (barbellBridgeFwd n hn k (by omega)).snoc
      (show GaugePaths.gaugeAdj (V := Fin n)
          ((⟨2 + k, by omega⟩ : Fin n), decide (Even k))
          ((⟨2 + (k + 1), by omega⟩ : Fin n), decide (Even (k + 1))) from
        ⟨by
          intro h
          have := congrArg Fin.val h
          dsimp only at this
          omega,
         by
          simp only [Nat.even_add_one]
          by_cases he : Even k <;> simp [he]⟩)

private theorem barbellBridgeFwd_length (n : ℕ) (hn : 5 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n - 5), (barbellBridgeFwd n hn k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [barbellBridgeFwd, PotentialPaths.Walk.snoc_length, barbellBridgeFwd_length n hn k (by omega)]

private theorem barbellBridgeFwd_weight (n : ℕ) (hn : 5 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n - 5),
      (barbellBridgeFwd n hn k hk).weight
        (GaugePaths.gaugeWeight (fun i j => (barbellTable n i j : ℚ)) 0) = 0
  | 0, _ => rfl
  | k + 1, hk => by
    rw [barbellBridgeFwd, PotentialPaths.Walk.snoc_weight, barbellBridgeFwd_weight n hn k (by omega),
      zero_add]
    have htab : barbellTable n ⟨2 + k, by omega⟩ ⟨2 + (k + 1), by omega⟩ = 0 := by
      have hedge : IsBarbellEdge n ⟨2 + k, by omega⟩ ⟨2 + (k + 1), by omega⟩ := by
        unfold IsBarbellEdge
        have hmin : min (2 + k) (2 + (k + 1)) = 2 + k := min_eq_left (by omega)
        have hmax : max (2 + k) (2 + (k + 1)) = 2 + (k + 1) := max_eq_right (by omega)
        dsimp only
        rw [hmin, hmax]
        right; right; right; left
        omega
      simp [barbellTable, hedge]
    have htab_sym : barbellTable n ⟨2 + (k + 1), by omega⟩ ⟨2 + k, by omega⟩ = 0 := by
      rw [barbellTable_symm, htab]
    by_cases he : Even k
    · have hne : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp [GaugePaths.gaugeWeight, he, hne, htab_sym]
    · have he' : Even (k + 1) := by rwa [Nat.even_add_one]
      simp [GaugePaths.gaugeWeight, he, he', htab]

/-- The symmetric barbell table attains radius `(2n − 5) / (2n − 4)` for `n ≥ 5`.
Its reduced denominator is `2n − 4`. -/
theorem barbellTable_optimalRadius {n : ℕ} (hn : 5 ≤ n) :
    GaugeRadius.optimalRadius (fun i j => (barbellTable n i j : ℚ)) = barbellRadius n ∧
    (GaugeRadius.optimalRadius (fun i j => (barbellTable n i j : ℚ))).den = 2 * n - 4 := by
  have hsymQ : ∀ i j : Fin n, i ≠ j → (barbellTable n i j : ℚ) = (barbellTable n j i : ℚ) :=
    fun i j _ => by exact_mod_cast barbellTable_symm n i j
  have hup : GaugeRadius.optimalRadius (fun i j => (barbellTable n i j : ℚ)) ≤ barbellRadius n :=
    (GaugeRadius.exists_rat_iff_optimalRadius_le hsymQ (barbellRadius_nonneg n)).mp
      ⟨barbellPot n, barbellTable_pot_bound hn⟩
  have hlo : barbellRadius n ≤ GaugeRadius.optimalRadius (fun i j => (barbellTable n i j : ℚ)) := by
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
        rfl (Prod.ext hidx_a rfl) (barbellBridgeFwd n hn (n - 5) le_rfl)
    let pTri2 : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (va, bend) (va, !bend) :=
      .cons (show GaugePaths.gaugeAdj (V := Fin n) (va, bend) (vb, !bend) from
          ⟨by intro h; have := congrArg Fin.val h; simp [va, vb] at this; omega,
           by cases bend <;> simp⟩)
        (.cons (show GaugePaths.gaugeAdj (V := Fin n) (vb, !bend) (vc, bend) from
            ⟨by intro h; have := congrArg Fin.val h; simp [vb, vc] at this; omega,
             by cases bend <;> simp⟩)
          (.cons (show GaugePaths.gaugeAdj (V := Fin n) (vc, bend) (va, !bend) from
              ⟨by intro h; have := congrArg Fin.val h; simp [vc, va] at this; omega,
               by cases bend <;> simp⟩)
            (.nil (va, !bend))))
    let pBack : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (va, !bend) (v2, false) :=
      castWalk rfl rfl (flipReverse pFwd)
    let w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n)) (v2, false) (v2, false) :=
      pTri1.append (pFwd.append (pTri2.append pBack))
    have hw_len : w.length = 2 * n - 4 := by
      have hp1 : pTri1.length = 3 := rfl
      have hp2 : pFwd.length = n - 5 := by
        simp [pFwd, castWalk_length, barbellBridgeFwd_length]
      have hp3 : pTri2.length = 3 := rfl
      have hp4 : pBack.length = n - 5 := by
        simp [pBack, castWalk_length, flipReverse_length, hp2]
      have htot : w.length = pTri1.length + (pFwd.length + (pTri2.length + pBack.length)) := by
        simp [w, PotentialPaths.Walk.append_length]
      omega
    have hc20 : barbellTable n v2 v0 = 0 := by
      have hedge : IsBarbellEdge n v2 v0 := by
        unfold IsBarbellEdge
        simp [v2, v0]
      simp [barbellTable, v2, v0, hedge]
    have hc10 : barbellTable n v1 v0 = ((2 * n - 5 : ℕ) : ℤ) := by
      simp [barbellTable, v1, v0]
    have hc12 : barbellTable n v1 v2 = 0 := by
      have hedge : IsBarbellEdge n v1 v2 := by
        unfold IsBarbellEdge
        simp [v1, v2]
      simp [barbellTable, v1, v2, hedge]
    have hcab : barbellTable n va vb = 0 := by
      have hedge : IsBarbellEdge n va vb := by
        unfold IsBarbellEdge
        have hmin : min (n - 3) (n - 2) = n - 3 := min_eq_left (by omega)
        have hmax : max (n - 3) (n - 2) = n - 2 := max_eq_right (by omega)
        simp [va, vb, hmin, hmax]
      have hne01 : ¬ ((va.val = 0 ∧ vb.val = 1) ∨ (va.val = 1 ∧ vb.val = 0)) := by
        simp [va, vb]; omega
      simp [barbellTable, hne01, hedge]
    have hcbc : barbellTable n vb vc = 0 := by
      have hedge : IsBarbellEdge n vb vc := by
        unfold IsBarbellEdge
        have hmin : min (n - 2) (n - 1) = n - 2 := min_eq_left (by omega)
        have hmax : max (n - 2) (n - 1) = n - 1 := max_eq_right (by omega)
        simp [vb, vc, hmin, hmax]
      have hne01 : ¬ ((vb.val = 0 ∧ vc.val = 1) ∨ (vb.val = 1 ∧ vc.val = 0)) := by
        simp [vb, vc]; omega
      simp [barbellTable, hne01, hedge]
    have hcca : barbellTable n vc va = 0 := by
      have hedge : IsBarbellEdge n vc va := by
        unfold IsBarbellEdge
        have hmin : min (n - 1) (n - 3) = n - 3 := min_eq_right (by omega)
        have hmax : max (n - 1) (n - 3) = n - 1 := max_eq_left (by omega)
        simp [vc, va, hmin, hmax]
      have hne01 : ¬ ((vc.val = 0 ∧ va.val = 1) ∨ (vc.val = 1 ∧ va.val = 0)) := by
        simp [vc, va]; omega
      simp [barbellTable, hne01, hedge]
    have hp1_wt : pTri1.weight (GaugePaths.gaugeWeight (fun i j => (barbellTable n i j : ℚ)) 0) =
        -((2 * n - 5 : ℕ) : ℚ) := by
      simp [pTri1, PotentialPaths.Walk.weight, GaugePaths.gaugeWeight, hc20, hc10, hc12]
    have hp2_wt : pFwd.weight (GaugePaths.gaugeWeight (fun i j => (barbellTable n i j : ℚ)) 0) = 0 := by
      simp [pFwd, castWalk_weight, barbellBridgeFwd_weight]
    have hp3_wt : pTri2.weight (GaugePaths.gaugeWeight (fun i j => (barbellTable n i j : ℚ)) 0) = 0 := by
      have hcba : barbellTable n vb va = 0 := by rw [barbellTable_symm, hcab]
      have hccb : barbellTable n vc vb = 0 := by rw [barbellTable_symm, hcbc]
      have hcac : barbellTable n va vc = 0 := by rw [barbellTable_symm, hcca]
      dsimp only [pTri2, PotentialPaths.Walk.weight]
      cases hbend : bend
      · simp [GaugePaths.gaugeWeight, hcab, hccb, hcca]
      · simp [GaugePaths.gaugeWeight, hcba, hcbc, hcac]
    have hp4_wt : pBack.weight (GaugePaths.gaugeWeight (fun i j => (barbellTable n i j : ℚ)) 0) = 0 := by
      rw [castWalk_weight, flipReverse_weight _ (gaugeWeight_flipVertex_symm 0 hsymQ), hp2_wt]
    have hw_wt : w.weight (GaugePaths.gaugeWeight (fun i j => (barbellTable n i j : ℚ)) 0) =
        -((2 * n - 5 : ℕ) : ℚ) := by
      simp [w, PotentialPaths.Walk.append_weight, hp1_wt, hp2_wt, hp3_wt, hp4_wt]
    have hbound :=
      GaugeRadius.walk_ratio_le_optimalRadius (fun i j => (barbellTable n i j : ℚ)) w
        (by rw [hw_len]; omega) (by rw [hw_len]; simp)
    rw [hw_len, hw_wt, neg_neg] at hbound
    exact hbound
  have hopt : GaugeRadius.optimalRadius (fun i j => (barbellTable n i j : ℚ)) = barbellRadius n :=
    le_antisymm hup hlo
  refine ⟨hopt, ?_⟩
  rw [hopt, barbellRadius]
  have hcop : Nat.Coprime (2 * n - 5) (2 * n - 4) := by
    have hsucc : 2 * n - 4 = (2 * n - 5) + 1 := by omega
    rw [hsucc]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact rat_den_div_of_coprime (by omega) hcop

/-- The symmetric denominator bound `2n - 4` is sharp for each `n ≥ 4`. -/
theorem exists_symm_int_table_den_eq (n : ℕ) (hn : 4 ≤ n) :
    ∃ c : Fin n → Fin n → ℤ,
      (∀ i j : Fin n, c i j = c j i) ∧
      (GaugeRadius.optimalRadius (fun i j => (c i j : ℚ))).den = 2 * n - 4 := by
  by_cases h4 : n = 4
  · subst h4
    exact ⟨ex4UnitEdge, ex4UnitEdge_symm, ex4UnitEdge_optimalRadius.2⟩
  · exact ⟨barbellTable n, barbellTable_symm n, (barbellTable_optimalRadius (by omega)).2⟩

/-- Hamiltonian cycle vertex order on `Fin n × Bool` for `n ≥ 3`. -/
def hamVert (n : ℕ) (hn : 3 ≤ n) (k : Fin (2 * n)) : Fin n × Bool :=
  if Odd n then
    (⟨k.val % n, Nat.mod_lt _ (by omega)⟩, decide (Odd k.val))
  else if hk : k.val < n then
    (⟨k.val, hk⟩, decide (Odd k.val))
  else
    (⟨(1 + 2 * n - k.val) % n, Nat.mod_lt _ (by omega)⟩, decide (Odd k.val))

/-- Inverse of `hamVert` on `Fin n × Bool` for `n ≥ 3`. -/
def hamInv (n : ℕ) (hn : 3 ≤ n) (x : Fin n × Bool) : Fin (2 * n) :=
  if Odd n then
    if decide (Odd x.1.val) = x.2 then
      ⟨x.1.val, by omega⟩
    else
      ⟨x.1.val + n, by omega⟩
  else if decide (Odd x.1.val) = x.2 then
    ⟨x.1.val, by omega⟩
  else
    ⟨n + (1 + n - x.1.val) % n, by
      have hlt : (1 + n - x.1.val) % n < n := Nat.mod_lt _ (by omega)
      omega⟩

private theorem hamInv_hamVert {n : ℕ} (hn : 3 ≤ n) (k : Fin (2 * n)) :
    hamInv n hn (hamVert n hn k) = k := by
  ext
  unfold hamInv hamVert
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    by_cases hlt : k.val < n
    · have hmod : k.val % n = k.val := Nat.mod_eq_of_lt hlt
      simp [hmod]
    · have hmod : k.val % n = k.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hne : decide (Odd (k.val - n)) ≠ decide (Odd k.val) := by
        have hadd : k.val = (k.val - n) + n := by omega
        have hiff : Odd k.val ↔ ¬ Odd (k.val - n) := by
          rw [hadd, Nat.odd_add, ← Nat.not_odd_iff_even]
          simp [hodd]
        by_cases hk : Odd (k.val - n)
        · have hk' : ¬ Odd k.val := fun h => (hiff.mp h) hk
          simp [hk, hk']
        · have hk' : Odd k.val := hiff.mpr hk
          simp [hk, hk']
      simp only [hmod, hne, ↓reduceIte]
      omega
  · simp only [hodd, ↓reduceIte]
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    by_cases hlt : k.val < n
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      let t := k.val - n
      have ht : t < n := by omega
      have hval : 1 + 2 * n - k.val = 1 + n - t := by omega
      have hodd_step : decide (Odd ((1 + 2 * n - k.val) % n)) ≠ decide (Odd k.val) := by
        have hk_par : Odd k.val ↔ Odd t := by
          have hk_eq : k.val = t + n := by omega
          rw [hk_eq, Nat.odd_add]
          simp [heven]
        have hmod_par : Odd ((1 + n - t) % n) ↔ ¬ Odd t := by
          by_cases ht0 : t = 0
          · rw [ht0]
            have h1 : (1 + n - 0) % n = 1 := by
              have : 1 + n - 0 = 1 + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            decide
          · by_cases ht1 : t = 1
            · rw [ht1]
              have h0 : (1 + n - 1) % n = 0 := by
                have : 1 + n - 1 = n := by omega
                rw [this, Nat.mod_self]
              rw [h0]
              decide
            · have hlt' : 1 + n - t < n := by omega
              rw [Nat.mod_eq_of_lt hlt']
              have hsum : (1 + n - t) + t = n + 1 := by omega
              have hodd_sum : Odd ((1 + n - t) + t) := by
                rw [hsum, Nat.odd_add]
                simp [heven]
              rw [Nat.odd_add, ← Nat.not_odd_iff_even] at hodd_sum
              tauto
        rw [hval]
        by_cases hot : Odd t
        · have hk1 : Odd k.val := hk_par.mpr hot
          have hm1 : ¬ Odd ((1 + n - t) % n) := fun h => (hmod_par.mp h) hot
          simp [hk1, hm1]
        · have hk1 : ¬ Odd k.val := fun h => hot (hk_par.mp h)
          have hm1 : Odd ((1 + n - t) % n) := hmod_par.mpr hot
          simp [hk1, hm1]
      simp only [hodd_step, ↓reduceIte]
      have hinv_t : (1 + n - (1 + 2 * n - k.val) % n) % n = t := by
        rw [hval]
        by_cases ht0 : t = 0
        · rw [ht0]
          have h1 : (1 + n - 0) % n = 1 := by
            have : 1 + n - 0 = 1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : 1 + n - 1 = n := by omega
          rw [this, Nat.mod_self]
        · by_cases ht1 : t = 1
          · rw [ht1]
            have h1 : (1 + n - 1) % n = 0 := by
              have : 1 + n - 1 = n := by omega
              rw [this, Nat.mod_self]
            rw [h1]
            have : 1 + n - 0 = 1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hlt' : 1 + n - t < n := by omega
            rw [Nat.mod_eq_of_lt hlt']
            have hback : 1 + n - (1 + n - t) = t := by omega
            rw [hback, Nat.mod_eq_of_lt ht]
      rw [hinv_t]
      omega

private theorem hamVert_hamInv {n : ℕ} (hn : 3 ≤ n) (x : Fin n × Bool) :
    hamVert n hn (hamInv n hn x) = x := by
  have hinj : Function.Injective (hamVert n hn) := Function.LeftInverse.injective (hamInv_hamVert hn)
  have hsurj : Function.Surjective (hamVert n hn) := by
    have hcard : Fintype.card (Fin (2 * n)) = Fintype.card (Fin n × Bool) := by
      simp [GaugePaths.card_prod_bool, mul_comm]
    exact (Fintype.bijective_iff_injective_and_card (hamVert n hn)).mpr ⟨hinj, hcard⟩ |>.2
  rcases hsurj x with ⟨k, rfl⟩
  rw [hamInv_hamVert]

private theorem hamVert_adj {n : ℕ} (hn : 3 ≤ n) (k : Fin (2 * n)) :
    GaugePaths.gaugeAdj (hamVert n hn k)
      (hamVert n hn ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩) := by
  have hsnd : decide (Odd k.val) ≠ decide (Odd ((k.val + 1) % (2 * n))) := by
    have heven2n : Even (2 * n) := ⟨n, by omega⟩
    have hpar : Odd ((k.val + 1) % (2 * n)) ↔ Odd (k.val + 1) := by
      by_cases hlt : k.val + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : k.val + 1 = 2 * n := by omega
        rw [heq, Nat.mod_self]
        simp [heven2n]
    have hne_odd : Odd ((k.val + 1) % (2 * n)) ↔ ¬ Odd k.val := by
      rw [hpar, Nat.odd_add, ← Nat.not_odd_iff_even]
      simp
    by_cases hk : Odd k.val
    · have hk1 : ¬ Odd ((k.val + 1) % (2 * n)) := fun h => (hne_odd.mp h) hk
      simp [hk, hk1]
    · have hk1 : Odd ((k.val + 1) % (2 * n)) := hne_odd.mpr hk
      simp [hk, hk1]
  unfold hamVert
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    refine ⟨?_, hsnd⟩
    intro heq
    have hval : k.val % n = ((k.val + 1) % (2 * n)) % n := congrArg Fin.val heq
    have hmod2 : ((k.val + 1) % (2 * n)) % n = (k.val + 1) % n :=
      Nat.mod_mod_of_dvd (k.val + 1) ⟨2, by omega⟩
    rw [hmod2] at hval
    have hlt : k.val % n < n := Nat.mod_lt _ (by omega)
    by_cases hwrap : k.val % n + 1 < n
    · have : (k.val + 1) % n = k.val % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hwrap]
      omega
    · have : (k.val + 1) % n = 0 := by
        have hsum : k.val % n + 1 = n := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hsum, Nat.mod_self]
      omega
  · simp only [hodd, ↓reduceIte]
    have hn4 : 4 ≤ n := by
      rcases lt_or_ge n 4 with hlt | hge
      · have hn3 : n = 3 := by omega
        exact False.elim (hodd (hn3 ▸ ⟨1, rfl⟩))
      · exact hge
    by_cases hk1 : k.val + 1 < n
    · have hk0 : k.val < n := by omega
      have hmod : (k.val + 1) % (2 * n) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hk0, hmod, hk1, ↓reduceDIte]
      refine ⟨?_, by simpa [hmod] using hsnd⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · by_cases hk2 : k.val + 1 = n
      · have hk0 : k.val < n := by omega
        have hmod : (k.val + 1) % (2 * n) = n := by rw [hk2, Nat.mod_eq_of_lt (by omega)]
        simp only [hk0, hmod, lt_irrefl, ↓reduceDIte]
        refine ⟨?_, by simpa [hmod] using hsnd⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have h1 : (1 + 2 * n - n) % n = 1 := by
          have : 1 + 2 * n - n = 1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hval
        omega
      · by_cases hk3 : k.val + 1 < 2 * n
        · have hk0 : ¬ k.val < n := by omega
          have hmod : (k.val + 1) % (2 * n) = k.val + 1 := Nat.mod_eq_of_lt hk3
          have hk1' : ¬ k.val + 1 < n := by omega
          simp only [hk0, hmod, hk1', ↓reduceDIte]
          refine ⟨?_, by simpa [hmod] using hsnd⟩
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          have hsucc : 1 + 2 * n - k.val = (1 + 2 * n - (k.val + 1)) + 1 := by omega
          rw [hsucc] at hval
          set a := 1 + 2 * n - (k.val + 1)
          have hlt : a % n < n := Nat.mod_lt _ (by omega)
          by_cases hwrap : a % n + 1 < n
          · have : (a + 1) % n = a % n + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hwrap]
            omega
          · have : (a + 1) % n = 0 := by
              have hsum : a % n + 1 = n := by omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hsum, Nat.mod_self]
            omega
        · have hk_last : k.val = 2 * n - 1 := by omega
          have hk0 : ¬ k.val < n := by omega
          have hmod : (k.val + 1) % (2 * n) = 0 := by
            have : k.val + 1 = 2 * n := by omega
            rw [this, Nat.mod_self]
          have h0lt : 0 < n := by omega
          simp only [hk0, hmod, h0lt, ↓reduceDIte]
          refine ⟨?_, by simpa [hmod] using hsnd⟩
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          have h2 : (1 + 2 * n - k.val) % n = 2 := by
            have : 1 + 2 * n - k.val = 2 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [h2] at hval
          omega

/-- Target optimal radius `(2n - 1) / (2n)` of the asymmetric cycle family. -/
def asymRadius (n : ℕ) : ℚ :=
  ((2 * n - 1 : ℕ) : ℚ) / ((2 * n : ℕ) : ℚ)

/-- Graph potential along the Hamiltonian cycle on `Fin n × Bool`. -/
def asymPot (n : ℕ) (hn : 3 ≤ n) (x : Fin n × Bool) : ℚ :=
  ((hamInv n hn x).val : ℚ) * asymRadius n

/-- Integer table on `Fin n` with optimal radius `(2n - 1) / (2n)` and reduced denominator `2n`. -/
def asymTable (n : ℕ) (hn : 3 ≤ n) (i j : Fin n) : ℤ :=
  let ku := (hamInv n hn (i, false)).val
  let kv := (hamInv n hn (j, true)).val
  if ku = 0 ∧ kv = 2 * n - 1 then
    ((2 * n - 1 : ℕ) : ℤ)
  else if kv = ku + 1 ∨ ku = kv + 1 then
    0
  else
    round (asymPot n hn (j, true) - asymPot n hn (i, false))

private theorem asymPot_isPotential {n : ℕ} (hn : 3 ≤ n) :
    PotentialPaths.IsPotential (GaugePaths.gaugeAdj (V := Fin n))
      (GaugePaths.gaugeWeight (fun i j => (asymTable n hn i j : ℚ)) (asymRadius n))
      (asymPot n hn) := by
  have hr0 : 0 ≤ asymRadius n := by unfold asymRadius; positivity
  have hhalf : (1 : ℚ) / 2 ≤ asymRadius n := by
    unfold asymRadius
    have hden : (0 : ℚ) < ((2 * n : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * n)
    rw [div_le_div_iff₀ (by norm_num) hden]
    have hcast : ((2 * n : ℕ) : ℚ) ≤ 2 * ((2 * n - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 2 * n ≤ 2 * (2 * n - 1))
    linarith
  have hmul : ((2 * n : ℕ) : ℚ) * asymRadius n = ((2 * n - 1 : ℕ) : ℚ) := by
    unfold asymRadius
    have hden : ((2 * n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
    exact mul_div_cancel₀ _ hden
  intro x y hxy
  rcases x with ⟨a, ba⟩
  rcases y with ⟨b, bb⟩
  rcases hxy with ⟨hab, hba⟩
  cases ba <;> cases bb
  · exact False.elim (hba rfl)
  · simp only [GaugePaths.gaugeWeight]
    by_cases hclose : (hamInv n hn (a, false)).val = 0 ∧ (hamInv n hn (b, true)).val = 2 * n - 1
    · have htab : (asymTable n hn a b : ℚ) = ((2 * n - 1 : ℕ) : ℚ) := by
        simp [asymTable, hclose]
      rw [htab]
      simp only [asymPot, hclose.1, hclose.2, Nat.cast_zero, zero_mul, zero_add]
      have hcast : ((2 * n - 1 : ℕ) : ℚ) + 1 = ((2 * n : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * n - 1 + 1 = 2 * n)
      nlinarith
    · by_cases hadj_k :
          (hamInv n hn (b, true)).val = (hamInv n hn (a, false)).val + 1 ∨
          (hamInv n hn (a, false)).val = (hamInv n hn (b, true)).val + 1
      · have htab : (asymTable n hn a b : ℚ) = 0 := by
          simp [asymTable, hclose, hadj_k]
        rw [htab, zero_add]
        simp only [asymPot]
        rcases hadj_k with h1 | h2
        · rw [h1]; push_cast; linarith
        · rw [h2]; push_cast; linarith
      · have htab : (asymTable n hn a b : ℚ) =
            (round (asymPot n hn (b, true) - asymPot n hn (a, false)) : ℚ) := by
          simp [asymTable, hclose, hadj_k]
        rw [htab]
        have hrnd := (abs_le.mp (abs_sub_round (asymPot n hn (b, true) - asymPot n hn (a, false)))).2
        linarith
  · simp only [GaugePaths.gaugeWeight]
    by_cases hclose : (hamInv n hn (b, false)).val = 0 ∧ (hamInv n hn (a, true)).val = 2 * n - 1
    · have htab : (asymTable n hn b a : ℚ) = ((2 * n - 1 : ℕ) : ℚ) := by
        simp [asymTable, hclose]
      rw [htab]
      simp only [asymPot, hclose.1, hclose.2, Nat.cast_zero, zero_mul]
      have hcast : ((2 * n - 1 : ℕ) : ℚ) + 1 = ((2 * n : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * n - 1 + 1 = 2 * n)
      nlinarith
    · by_cases hadj_k :
          (hamInv n hn (a, true)).val = (hamInv n hn (b, false)).val + 1 ∨
          (hamInv n hn (b, false)).val = (hamInv n hn (a, true)).val + 1
      · have htab : (asymTable n hn b a : ℚ) = 0 := by
          simp [asymTable, hclose, hadj_k]
        rw [htab, neg_zero, zero_add]
        simp only [asymPot]
        rcases hadj_k with h1 | h2
        · rw [h1]; push_cast; linarith
        · rw [h2]; push_cast; linarith
      · have htab : (asymTable n hn b a : ℚ) =
            (round (asymPot n hn (a, true) - asymPot n hn (b, false)) : ℚ) := by
          simp [asymTable, hclose, hadj_k]
        rw [htab]
        have hrnd := (abs_le.mp (abs_sub_round (asymPot n hn (a, true) - asymPot n hn (b, false)))).1
        linarith
  · exact False.elim (hba rfl)

private def hamPath (n : ℕ) (hn : 3 ≤ n) :
    ∀ (k : ℕ) (hk : k < 2 * n),
      PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin n))
        (hamVert n hn ⟨0, by omega⟩) (hamVert n hn ⟨k, hk⟩)
  | 0, _ => .nil _
  | k + 1, hk =>
    (hamPath n hn k (by omega)).snoc (by
      have hstep := hamVert_adj hn ⟨k, by omega⟩
      have hmod : (k + 1) % (2 * n) = k + 1 := Nat.mod_eq_of_lt hk
      simpa [hmod] using hstep)

private theorem hamPath_length (n : ℕ) (hn : 3 ≤ n) :
    ∀ (k : ℕ) (hk : k < 2 * n), (hamPath n hn k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [hamPath, PotentialPaths.Walk.snoc_length, hamPath_length n hn k (by omega)]

private theorem hamPath_weight (n : ℕ) (hn : 3 ≤ n) :
    ∀ (k : ℕ) (hk : k < 2 * n),
      (hamPath n hn k hk).weight
        (GaugePaths.gaugeWeight (fun i j => (asymTable n hn i j : ℚ)) 0) = 0
  | 0, _ => rfl
  | k + 1, hk => by
    rw [hamPath, PotentialPaths.Walk.snoc_weight, hamPath_weight n hn k (by omega), zero_add]
    set u := hamVert n hn ⟨k, by omega⟩
    set v := hamVert n hn ⟨k + 1, hk⟩
    have hu_inv : (hamInv n hn u).val = k := congrArg Fin.val (hamInv_hamVert hn ⟨k, by omega⟩)
    have hv_inv : (hamInv n hn v).val = k + 1 := congrArg Fin.val (hamInv_hamVert hn ⟨k + 1, hk⟩)
    have hstep : GaugePaths.gaugeAdj u v := by
      have := hamVert_adj hn ⟨k, by omega⟩
      have hmod : (k + 1) % (2 * n) = k + 1 := Nat.mod_eq_of_lt hk
      simpa [u, v, hmod] using this
    rcases hu : u with ⟨a, ba⟩
    rcases hv : v with ⟨b, bb⟩
    have hstep' : GaugePaths.gaugeAdj (a, ba) (b, bb) := by simpa [hu, hv] using hstep
    have hu_inv' : (hamInv n hn (a, ba)).val = k := by simpa [hu] using hu_inv
    have hv_inv' : (hamInv n hn (b, bb)).val = k + 1 := by simpa [hv] using hv_inv
    rcases hstep' with ⟨_, hba⟩
    cases ba <;> cases bb
    · exact False.elim (hba rfl)
    · have hnot : ¬ (k = 0 ∧ k + 1 = 2 * n - 1) := by omega
      simp [GaugePaths.gaugeWeight, asymTable, hu_inv', hv_inv', hnot]
    · have hnot : ¬ (k + 1 = 0 ∧ k = 2 * n - 1) := by omega
      simp [GaugePaths.gaugeWeight, asymTable, hu_inv', hv_inv', hnot]
    · exact False.elim (hba rfl)

/-- The asymmetric table attains radius `(2n − 1) / (2n)` for `n ≥ 3`.
Its reduced denominator is `2n`. -/
theorem asymTable_optimalRadius {n : ℕ} (hn : 3 ≤ n) :
    GaugeRadius.optimalRadius (fun i j => (asymTable n hn i j : ℚ)) = asymRadius n ∧
    (GaugeRadius.optimalRadius (fun i j => (asymTable n hn i j : ℚ))).den = 2 * n := by
  have hr0 : 0 ≤ asymRadius n := by unfold asymRadius; positivity
  have hup : GaugeRadius.optimalRadius (fun i j => (asymTable n hn i j : ℚ)) ≤ asymRadius n := by
    refine (GaugeRadius.optimalRadius_le_iff _ _).mpr ⟨hr0, ?_⟩
    intro v w hpos _
    have hnonneg :
        0 ≤ w.weight (GaugePaths.gaugeWeight (fun i j => (asymTable n hn i j : ℚ)) (asymRadius n)) :=
      PotentialPaths.closed_walk_weight_nonneg_of_feasible ⟨asymPot n hn, asymPot_isPotential hn⟩ w
    rw [GaugeRadius.walk_weight_gaugeWeight] at hnonneg
    have hl : (0 : ℚ) < (w.length : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
    exact (div_le_iff₀ hl).mpr (by linarith)
  have hlo : asymRadius n ≤ GaugeRadius.optimalRadius (fun i j => (asymTable n hn i j : ℚ)) := by
    have hclose_adj :
        GaugePaths.gaugeAdj (hamVert n hn ⟨2 * n - 1, by omega⟩) (hamVert n hn ⟨0, by omega⟩) := by
      have := hamVert_adj hn ⟨2 * n - 1, by omega⟩
      have hmod : (2 * n - 1 + 1) % (2 * n) = 0 := by
        have hsum : 2 * n - 1 + 1 = 2 * n := by omega
        rw [hsum, Nat.mod_self]
      simpa [hmod] using this
    let w := (hamPath n hn (2 * n - 1) (by omega)).snoc hclose_adj
    have hw_len : w.length = 2 * n := by
      simp [w, PotentialPaths.Walk.snoc_length, hamPath_length]
      omega
    have hw_wt :
        w.weight (GaugePaths.gaugeWeight (fun i j => (asymTable n hn i j : ℚ)) 0) =
          -((2 * n - 1 : ℕ) : ℚ) := by
      rw [PotentialPaths.Walk.snoc_weight, hamPath_weight, zero_add]
      set u := hamVert n hn ⟨2 * n - 1, by omega⟩
      set v := hamVert n hn ⟨0, by omega⟩
      have hu_inv : (hamInv n hn u).val = 2 * n - 1 :=
        congrArg Fin.val (hamInv_hamVert hn ⟨2 * n - 1, by omega⟩)
      have hv_inv : (hamInv n hn v).val = 0 :=
        congrArg Fin.val (hamInv_hamVert hn ⟨0, by omega⟩)
      have hu_snd : u.2 = true := by
        have hodd_last : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
        unfold u hamVert
        split <;> simp [hodd_last]
        split <;> simp [hodd_last]
      have hv_snd : v.2 = false := by
        have hnot_odd : ¬ Odd 0 := by decide
        unfold v hamVert
        split <;> simp [hnot_odd]
        split <;> simp [hnot_odd]
      rcases hu : u with ⟨a, ba⟩
      rcases hv : v with ⟨b, bb⟩
      rw [hu] at hu_inv hu_snd
      rw [hv] at hv_inv hv_snd
      simp only at hu_snd hv_snd
      subst hu_snd
      subst hv_snd
      simp [GaugePaths.gaugeWeight, asymTable, hu_inv, hv_inv]
    have hbound :=
      GaugeRadius.walk_ratio_le_optimalRadius (fun i j => (asymTable n hn i j : ℚ)) w
        (by rw [hw_len]; omega) (by rw [hw_len]; simp)
    rw [hw_len, hw_wt, neg_neg] at hbound
    exact hbound
  have hopt : GaugeRadius.optimalRadius (fun i j => (asymTable n hn i j : ℚ)) = asymRadius n :=
    le_antisymm hup hlo
  refine ⟨hopt, ?_⟩
  rw [hopt, asymRadius]
  have hcop : Nat.Coprime (2 * n - 1) (2 * n) := by
    have hsucc : 2 * n = (2 * n - 1) + 1 := by omega
    rw [hsucc]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact rat_den_div_of_coprime (by omega) hcop

/-- The general denominator bound `2n` is sharp for each `n ≥ 3`. -/
theorem exists_int_table_den_eq (n : ℕ) (hn : 3 ≤ n) :
    ∃ c : Fin n → Fin n → ℤ,
      (GaugeRadius.optimalRadius (fun i j => (c i j : ℚ))).den = 2 * n :=
  ⟨asymTable n hn, (asymTable_optimalRadius hn).2⟩

end SharpFamilies

end GaugeAlternating

#print axioms GaugeAlternating.closed_walk_even_length
#print axioms GaugeAlternating.closed_walk_length_two_base_weight
#print axioms GaugeAlternating.split_closed_walk_of_not_simple
#print axioms GaugeAlternating.exists_simple_closed_walk_ratio_ge
#print axioms GaugeAlternating.exists_simple_closed_walk_abs_ratio_ge
#print axioms GaugeAlternating.exists_simple_negative_closed_walk
#print axioms GaugeAlternating.exists_simple_tight_walk_of_pos
#print axioms GaugeAlternating.optimalRadius_le_iff_simple
#print axioms GaugeAlternating.int_optimalRadius_den_dvd_even_length
#print axioms GaugeAlternating.int_optimalRadius_den_le
#print axioms GaugeAlternating.interval_solve_none_implies_simple_negative_walk
#print axioms GaugeAlternating.interval_exists_rat_iff_no_simple_negative_walk
#print axioms GaugeAlternating.interval_exists_real_iff_no_simple_negative_walk
#print axioms GaugeAlternating.split_of_not_nonCrossing
#print axioms GaugeAlternating.noncrossing_simple_closed_walk_length_bound
#print axioms GaugeAlternating.optimalRadius_eq_zero_of_card_le_three
#print axioms GaugeAlternating.exists_simple_tight_walk_symm_of_pos
#print axioms GaugeAlternating.int_optimalRadius_den_le_symm
#print axioms GaugeAlternating.interval_exists_rat_iff_no_short_simple_negative_walk_symm
#print axioms GaugeAlternating.interval_exists_real_iff_no_short_simple_negative_walk_symm
#print axioms GaugeAlternating.ex4UnitEdge_optimalRadius
#print axioms GaugeAlternating.barbellTable_optimalRadius
#print axioms GaugeAlternating.exists_symm_int_table_den_eq
#print axioms GaugeAlternating.asymTable_optimalRadius
#print axioms GaugeAlternating.exists_int_table_den_eq
