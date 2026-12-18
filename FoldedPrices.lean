import LeafThresholds

/-!
# Folded leaf prices

A distance modulo `2k` determines the distance modulo `k`.
An endpoint threshold bounds all the leaf lengths on one side.
-/

namespace HalfCuts

noncomputable section

variable {V : Type}

/-- The residue modulo `2k` is at most `k`. -/
theorem folded_residue_le {k : ℕ} (hk : 0 < k) (q : V → ℕ) (i : V) :
    residue (2 * k) (q i) ≤ k := by
  unfold residue
  have hmod := Nat.mod_lt (q i) (by omega : 0 < 2 * k)
  omega

/-- The distance modulo `k` is the minimum of two distances. -/
theorem residue_eq_folded {k : ℕ} (hk : 0 < k) (q : V → ℕ) (i : V) :
    residue k (q i) =
      min (residue (2 * k) (q i)) (k - residue (2 * k) (q i)) := by
  let t := q i % (2 * k)
  have ht : t < 2 * k := Nat.mod_lt _ (by omega)
  have hmod : t % k = q i % k := by
    exact Nat.mod_mod_of_dvd (q i) ⟨2, by omega⟩
  unfold residue
  change min (q i % k) (k - q i % k) =
    min (min t (2 * k - t)) (k - min t (2 * k - t))
  by_cases htk : t < k
  · have htkmod : t % k = t := Nat.mod_eq_of_lt htk
    rw [← hmod, htkmod]
    omega
  by_cases hteq : t = k
  · have hqmod : q i % k = 0 := by
      rw [← hmod, hteq]
      simp
    rw [hteq, hqmod]
    omega
  have hkt : k < t := by omega
  have hsub : t - k < k := by omega
  have htmod : t % k = t - k := by
    calc
      t % k = (k + (t - k)) % k := by rw [Nat.add_sub_of_le hkt.le]
      _ = (t - k) % k := by simp
      _ = t - k := Nat.mod_eq_of_lt hsub
  rw [← hmod, htmod]
  omega

/-- One endpoint threshold covers all lengths when the folded residues use one side. -/
theorem exists_common_threshold_price {k W : ℕ} (hk : 0 < k) (hW : W < k)
    (q : V → ℕ)
    (hside : (∀ i, residue (2 * k) (q i) ≤ W) ∨
      (∀ i, k ≤ W + residue (2 * k) (q i))) :
    ∃ a < k, (∀ i, q i ≤ k * thresholdPrice k q a i + W ∧
        k * thresholdPrice k q a i ≤ q i + W) ∧
      (∀ i j, thresholdPrice k q a i % 2 = thresholdPrice k q a j % 2) ∧
      ∃ R : Finset ℕ, R ⊆ Finset.range k ∧ k ≤ R.card + W ∧
        ∀ u ∈ R, thresholdPrice k q u = thresholdPrice k q a := by
  rcases hside with hlow | hhigh
  · refine ⟨k - 1, by omega, ?_, ?_, ?_⟩
    · intro i
      let t := q i % (2 * k)
      have ht : t < 2 * k := Nat.mod_lt _ (by omega)
      have hq : q i = 2 * k * (q i / (2 * k)) + t := by
        dsimp only [t]
        simpa [Nat.mul_comm] using (Nat.div_add_mod (q i) (2 * k)).symm
      have hr := hlow i
      unfold residue at hr
      change q i ≤ k * (2 * (q i / (2 * k)) +
          ((if k - 1 < t then 1 else 0) + if 2 * k ≤ t + (k - 1) then 1 else 0)) + W ∧
        k * (2 * (q i / (2 * k)) +
          ((if k - 1 < t then 1 else 0) + if 2 * k ≤ t + (k - 1) then 1 else 0)) ≤ q i + W
      by_cases htk : t ≤ k
      · have hmin : min t (2 * k - t) = t := min_eq_left (by omega)
        rw [hmin] at hr
        have htW : t ≤ W := hr
        have hfirst : ¬ k - 1 < t := by omega
        have hsecond : ¬ 2 * k ≤ t + (k - 1) := by omega
        simp only [if_neg hfirst, if_neg hsecond, zero_add, add_zero]
        constructor
        · calc
            q i = 2 * k * (q i / (2 * k)) + t := hq
            _ ≤ 2 * k * (q i / (2 * k)) + W := Nat.add_le_add_left htW _
            _ = k * (2 * (q i / (2 * k))) + W := by ring
        · calc
            k * (2 * (q i / (2 * k))) ≤
                2 * k * (q i / (2 * k)) + t + W := by nlinarith
            _ = q i + W := (congrArg (fun z => z + W) hq).symm
      · have hfirst : k - 1 < t := by omega
        have hsecond : 2 * k ≤ t + (k - 1) := by omega
        have hmin : min t (2 * k - t) = 2 * k - t := min_eq_right (by omega)
        rw [hmin] at hr
        have hgap : 2 * k ≤ t + W := by omega
        simp only [if_pos hfirst, if_pos hsecond]
        constructor
        · calc
            q i = 2 * k * (q i / (2 * k)) + t := hq
            _ ≤ 2 * k * (q i / (2 * k)) + 2 * k := Nat.add_le_add_left ht.le _
            _ ≤ k * (2 * (q i / (2 * k)) + (1 + 1)) + W := by
              nlinarith
        · calc
            k * (2 * (q i / (2 * k)) + (1 + 1)) =
                2 * k * (q i / (2 * k)) + 2 * k := by ring
            _ ≤ 2 * k * (q i / (2 * k)) + (t + W) :=
              Nat.add_le_add_left hgap _
            _ = 2 * k * (q i / (2 * k)) + t + W := by omega
            _ = q i + W := (congrArg (fun z => z + W) hq).symm
    · have heven (i : V) : thresholdPrice k q (k - 1) i % 2 = 0 := by
        let t := q i % (2 * k)
        have ht : t < 2 * k := Nat.mod_lt _ (by omega)
        have hr := hlow i
        unfold residue at hr
        change (2 * (q i / (2 * k)) +
          ((if k - 1 < t then 1 else 0) + if 2 * k ≤ t + (k - 1) then 1 else 0)) % 2 = 0
        by_cases htk : t ≤ k
        · have hmin : min t (2 * k - t) = t := min_eq_left (by omega)
          rw [hmin] at hr
          have hfirst : ¬ k - 1 < t := by omega
          have hsecond : ¬ 2 * k ≤ t + (k - 1) := by omega
          simp [hfirst, hsecond]
        · have hfirst : k - 1 < t := by omega
          have hsecond : 2 * k ≤ t + (k - 1) := by omega
          simp [hfirst, hsecond]
      intro i j
      rw [heven i, heven j]
    · refine ⟨Finset.Ico W k, ?_, ?_, ?_⟩
      · intro u hu
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2
      · rw [Nat.card_Ico]
        omega
      · intro u hu
        have hu' := Finset.mem_Ico.mp hu
        funext i
        let t := q i % (2 * k)
        have ht : t < 2 * k := Nat.mod_lt _ (by omega)
        have hr := hlow i
        unfold residue at hr
        change 2 * (q i / (2 * k)) +
            ((if u < t then 1 else 0) + if 2 * k ≤ t + u then 1 else 0) =
          2 * (q i / (2 * k)) +
            ((if k - 1 < t then 1 else 0) +
              if 2 * k ≤ t + (k - 1) then 1 else 0)
        by_cases htk : t ≤ k
        · have hmin : min t (2 * k - t) = t := min_eq_left (by omega)
          rw [hmin] at hr
          have huFirst : ¬u < t := by omega
          have huSecond : ¬2 * k ≤ t + u := by omega
          have haFirst : ¬k - 1 < t := by omega
          have haSecond : ¬2 * k ≤ t + (k - 1) := by omega
          simp [huFirst, huSecond, haFirst, haSecond]
        · have hmin : min t (2 * k - t) = 2 * k - t := min_eq_right (by omega)
          rw [hmin] at hr
          have huFirst : u < t := by omega
          have huSecond : 2 * k ≤ t + u := by omega
          have haFirst : k - 1 < t := by omega
          have haSecond : 2 * k ≤ t + (k - 1) := by omega
          simp [huFirst, huSecond, haFirst, haSecond]
  · refine ⟨0, hk, ?_, ?_, ?_⟩
    · intro i
      let t := q i % (2 * k)
      have ht : t < 2 * k := Nat.mod_lt _ (by omega)
      have hq : q i = 2 * k * (q i / (2 * k)) + t := by
        dsimp only [t]
        simpa [Nat.mul_comm] using (Nat.div_add_mod (q i) (2 * k)).symm
      have hr := hhigh i
      unfold residue at hr
      have htpos : 0 < t := by
        have hz : min t (2 * k - t) ≤ t := min_le_left _ _
        omega
      have hsecond : ¬ 2 * k ≤ t := by omega
      have hright : min t (2 * k - t) ≤ 2 * k - t := min_le_right _ _
      have htW : t ≤ k + W := by omega
      have hleft : k - W ≤ t := by
        have hz : min t (2 * k - t) ≤ t := min_le_left _ _
        omega
      have hgap : k ≤ t + W := by omega
      change q i ≤ k * (2 * (q i / (2 * k)) +
          ((if 0 < t then 1 else 0) + if 2 * k ≤ t + 0 then 1 else 0)) + W ∧
        k * (2 * (q i / (2 * k)) +
          ((if 0 < t then 1 else 0) + if 2 * k ≤ t + 0 then 1 else 0)) ≤ q i + W
      simp only [if_pos htpos, add_zero, if_neg hsecond]
      constructor
      · calc
          q i = 2 * k * (q i / (2 * k)) + t := hq
          _ ≤ 2 * k * (q i / (2 * k)) + (k + W) := Nat.add_le_add_left htW _
          _ = k * (2 * (q i / (2 * k)) + 1) + W := by ring
      · calc
          k * (2 * (q i / (2 * k)) + 1) =
              2 * k * (q i / (2 * k)) + k := by ring
          _ ≤ 2 * k * (q i / (2 * k)) + (t + W) := Nat.add_le_add_left hgap _
          _ = 2 * k * (q i / (2 * k)) + t + W := by omega
          _ = q i + W := (congrArg (fun z => z + W) hq).symm
    · have hodd (i : V) : thresholdPrice k q 0 i % 2 = 1 := by
        let t := q i % (2 * k)
        have ht : t < 2 * k := Nat.mod_lt _ (by omega)
        have hr := hhigh i
        unfold residue at hr
        have htpos : 0 < t := by
          have hz : min t (2 * k - t) ≤ t := min_le_left _ _
          omega
        have hsecond : ¬ 2 * k ≤ t := by omega
        change (2 * (q i / (2 * k)) +
          ((if 0 < t then 1 else 0) + if 2 * k ≤ t + 0 then 1 else 0)) % 2 = 1
        simp [htpos, hsecond]
      intro i j
      rw [hodd i, hodd j]
    · refine ⟨Finset.range (k - W), Finset.range_mono (Nat.sub_le k W), ?_, ?_⟩
      · simp
        omega
      · intro u hu
        have hu' := Finset.mem_range.mp hu
        funext i
        let t := q i % (2 * k)
        have ht : t < 2 * k := Nat.mod_lt _ (by omega)
        have hr := hhigh i
        unfold residue at hr
        change 2 * (q i / (2 * k)) +
            ((if u < t then 1 else 0) + if 2 * k ≤ t + u then 1 else 0) =
          2 * (q i / (2 * k)) +
            ((if 0 < t then 1 else 0) + if 2 * k ≤ t + 0 then 1 else 0)
        by_cases htk : t ≤ k
        · have hmin : min t (2 * k - t) = t := min_eq_left (by omega)
          rw [hmin] at hr
          have huFirst : u < t := by omega
          have huSecond : ¬2 * k ≤ t + u := by omega
          have haFirst : 0 < t := by omega
          have haSecond : ¬2 * k ≤ t := by omega
          simp only [if_pos huFirst, if_neg huSecond, if_pos haFirst, add_zero,
            if_neg haSecond]
        · have hmin : min t (2 * k - t) = 2 * k - t := min_eq_right (by omega)
          rw [hmin] at hr
          have huFirst : u < t := by omega
          have huSecond : ¬2 * k ≤ t + u := by omega
          have haFirst : 0 < t := by omega
          have haSecond : ¬2 * k ≤ t := by omega
          simp only [if_pos huFirst, if_neg huSecond, if_pos haFirst, add_zero,
            if_neg haSecond]

private theorem thresholdPrice_parity {k a : ℕ} (hk : 0 < k) (ha : a < k)
    (q : V → ℕ) (i : V) :
    thresholdPrice k q a i % 2 = if a < residue (2 * k) (q i) then 1 else 0 := by
  let t := q i % (2 * k)
  have ht : t < 2 * k := Nat.mod_lt _ (by omega)
  change (2 * (q i / (2 * k)) +
      ((if a < t then 1 else 0) + if 2 * k ≤ t + a then 1 else 0)) % 2 =
    if a < min t (2 * k - t) then 1 else 0
  split <;> split <;> split <;> omega

private theorem thresholdPrice_close_even {k W a : ℕ} (hk : 0 < k) (hW : W < k)
    (ha : a < k) (q : V → ℕ) (i : V)
    (hr : residue (2 * k) (q i) ≤ W)
    (hp : thresholdPrice k q a i % 2 = 0) :
    q i ≤ k * thresholdPrice k q a i + W ∧
      k * thresholdPrice k q a i ≤ q i + W := by
  let t := q i % (2 * k)
  have ht : t < 2 * k := Nat.mod_lt _ (by omega)
  have hq : q i = 2 * k * (q i / (2 * k)) + t := by
    dsimp only [t]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (q i) (2 * k)).symm
  unfold residue at hr
  change (2 * (q i / (2 * k)) +
    ((if a < t then 1 else 0) + if 2 * k ≤ t + a then 1 else 0)) % 2 = 0 at hp
  change q i ≤ k * (2 * (q i / (2 * k)) +
      ((if a < t then 1 else 0) + if 2 * k ≤ t + a then 1 else 0)) + W ∧
    k * (2 * (q i / (2 * k)) +
      ((if a < t then 1 else 0) + if 2 * k ≤ t + a then 1 else 0)) ≤ q i + W
  by_cases htk : t ≤ k
  · have hmin : min t (2 * k - t) = t := min_eq_left (by omega)
    rw [hmin] at hr
    have htW : t ≤ W := hr
    have hsecond : ¬2 * k ≤ t + a := by omega
    have hfirst : ¬a < t := by
      intro h
      simp only [if_pos h, if_neg hsecond, add_zero] at hp
      omega
    simp only [if_neg hfirst, if_neg hsecond, zero_add, add_zero]
    constructor
    · calc
        q i = 2 * k * (q i / (2 * k)) + t := hq
        _ ≤ 2 * k * (q i / (2 * k)) + W := Nat.add_le_add_left htW _
        _ = k * (2 * (q i / (2 * k))) + W := by ring
    · calc
        k * (2 * (q i / (2 * k))) ≤ 2 * k * (q i / (2 * k)) + t + W := by
          nlinarith
        _ = q i + W := (congrArg (fun z => z + W) hq).symm
  · have hmin : min t (2 * k - t) = 2 * k - t := min_eq_right (by omega)
    rw [hmin] at hr
    have hgap : 2 * k ≤ t + W := by omega
    have hfirst : a < t := by omega
    have hsecond : 2 * k ≤ t + a := by
      by_contra h
      simp only [if_pos hfirst, if_neg h, add_zero] at hp
      omega
    simp only [if_pos hfirst, if_pos hsecond]
    constructor
    · calc
        q i = 2 * k * (q i / (2 * k)) + t := hq
        _ ≤ 2 * k * (q i / (2 * k)) + 2 * k := Nat.add_le_add_left ht.le _
        _ ≤ k * (2 * (q i / (2 * k)) + (1 + 1)) + W := by nlinarith
    · calc
        k * (2 * (q i / (2 * k)) + (1 + 1)) =
            2 * k * (q i / (2 * k)) + 2 * k := by ring
        _ ≤ 2 * k * (q i / (2 * k)) + (t + W) := Nat.add_le_add_left hgap _
        _ = 2 * k * (q i / (2 * k)) + t + W := by omega
        _ = q i + W := (congrArg (fun z => z + W) hq).symm

private theorem thresholdPrice_close_odd {k W a : ℕ} (hk : 0 < k)
    (ha : a < k) (q : V → ℕ) (i : V)
    (hr : k ≤ W + residue (2 * k) (q i))
    (hp : thresholdPrice k q a i % 2 = 1) :
    q i ≤ k * thresholdPrice k q a i + W ∧
      k * thresholdPrice k q a i ≤ q i + W := by
  let t := q i % (2 * k)
  have ht : t < 2 * k := Nat.mod_lt _ (by omega)
  have hq : q i = 2 * k * (q i / (2 * k)) + t := by
    dsimp only [t]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (q i) (2 * k)).symm
  unfold residue at hr
  have hleft : k ≤ W + t := le_trans hr (Nat.add_le_add_left (min_le_left _ _) W)
  have hright : k ≤ W + (2 * k - t) :=
    le_trans hr (Nat.add_le_add_left (min_le_right _ _) W)
  have htW : t ≤ k + W := by omega
  have hgap : k ≤ t + W := by omega
  change (2 * (q i / (2 * k)) +
    ((if a < t then 1 else 0) + if 2 * k ≤ t + a then 1 else 0)) % 2 = 1 at hp
  change q i ≤ k * (2 * (q i / (2 * k)) +
      ((if a < t then 1 else 0) + if 2 * k ≤ t + a then 1 else 0)) + W ∧
    k * (2 * (q i / (2 * k)) +
      ((if a < t then 1 else 0) + if 2 * k ≤ t + a then 1 else 0)) ≤ q i + W
  have hfirst : a < t := by
    by_contra h
    have hsecond : ¬2 * k ≤ t + a := by omega
    simp only [if_neg h, if_neg hsecond, zero_add] at hp
    omega
  have hsecond : ¬2 * k ≤ t + a := by
    intro h
    simp only [if_pos hfirst, if_pos h] at hp
    omega
  simp only [if_pos hfirst, if_neg hsecond, add_zero]
  constructor
  · calc
      q i = 2 * k * (q i / (2 * k)) + t := hq
      _ ≤ 2 * k * (q i / (2 * k)) + (k + W) := Nat.add_le_add_left htW _
      _ = k * (2 * (q i / (2 * k)) + 1) + W := by ring
  · calc
      k * (2 * (q i / (2 * k)) + 1) = 2 * k * (q i / (2 * k)) + k := by ring
      _ ≤ 2 * k * (q i / (2 * k)) + (t + W) := Nat.add_le_add_left hgap _
      _ = 2 * k * (q i / (2 * k)) + t + W := by omega
      _ = q i + W := (congrArg (fun z => z + W) hq).symm

/-- A short mixed-level budget contains an exact common-parity threshold. -/
theorem exists_centered_threshold [Fintype V] [DecidableEq V]
    {k M d U : ℕ} (hk : 0 < k) (q : V → ℕ)
    (hU : U + d < k)
    (hsum : k * M = (∑ v, q v) + 2 * k + U)
    (hlev : ∀ a < k, (∑ v, thresholdPrice k q a v) + 2 ≤ M)
    (hmix : ∀ a < k, (∑ v, thresholdPrice k q a v) + 2 = M →
      ∀ i j, thresholdPrice k q a i % 2 = thresholdPrice k q a j % 2)
    (hside : (∃ i, residue (2 * k) (q i) = d ∧
        ∀ j, residue (2 * k) (q j) ≤ U + d) ∨
      (∃ i, k = residue (2 * k) (q i) + d ∧
        ∀ j, k ≤ U + d + residue (2 * k) (q j))) :
    ∃ a < k, (∀ i, q i ≤ k * thresholdPrice k q a i + (U + d) ∧
        k * thresholdPrice k q a i ≤ q i + (U + d)) ∧
      (∃ z, q z ≤ k * thresholdPrice k q a z + d ∧ k * thresholdPrice k q a z ≤ q z + d) ∧
      (∀ i j, thresholdPrice k q a i % 2 = thresholdPrice k q a j % 2) ∧
      (∑ i, thresholdPrice k q a i) + 2 = M := by
  let s := fun a => ∑ v, thresholdPrice k q a v
  let B := (Finset.range k).filter fun a => s a + 2 < M
  have hpoint (a : ℕ) (ha : a ∈ Finset.range k) :
      s a + 2 + (if s a + 2 < M then 1 else 0) ≤ M := by
    have hle := hlev a (Finset.mem_range.mp ha)
    change s a + 2 ≤ M at hle
    split <;> omega
  have htotal := Finset.sum_le_sum hpoint
  have hprices : ∑ a ∈ Finset.range k, s a = ∑ v, q v := thresholdPrice_sum hk q
  have hbool : (∑ a ∈ Finset.range k, if s a + 2 < M then 1 else 0) = B.card := by
    rw [Finset.sum_boole]
    rfl
  have htotal' : (∑ a ∈ Finset.range k, s a) + 2 * k + B.card ≤ k * M := by
    calc
      _ = ∑ a ∈ Finset.range k, (s a + 2 + if s a + 2 < M then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbool]
        simp [mul_comm]
      _ ≤ ∑ _a ∈ Finset.range k, M := htotal
      _ = k * M := by simp
  have hB : B.card ≤ U := by
    rw [hprices] at htotal'
    omega
  rcases hside with ⟨z, hz, hright⟩ | ⟨z, hz, hleft⟩
  · let R := Finset.Ico d k
    have hcard : B.card < R.card := by
      dsimp only [R]
      rw [Nat.card_Ico]
      omega
    obtain ⟨a, haR, haB⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
    have haI := Finset.mem_Ico.mp haR
    have haExact : s a + 2 = M := by
      have hnlt : ¬ s a + 2 < M := fun h => haB (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr haI.2, h⟩)
      have hle := hlev a haI.2
      change s a + 2 ≤ M at hle
      omega
    have hpar := hmix a haI.2 (by simpa only [s] using haExact)
    have hzpar : thresholdPrice k q a z % 2 = 0 := by
      rw [thresholdPrice_parity hk haI.2 q z, hz]
      simp [show ¬a < d by omega]
    have hw := thresholdPrice_close_even hk (show d < k by omega) haI.2 q z hz.le hzpar
    refine ⟨a, haI.2, ?_, ⟨z,hw⟩, hpar, by simpa only [s] using haExact⟩
    intro i
    apply thresholdPrice_close_even hk hU haI.2 q i (hright i)
    exact (hpar i z).trans hzpar
  · let R := Finset.range (k - d)
    have hcard : B.card < R.card := by
      dsimp only [R]
      simp only [Finset.card_range]
      omega
    obtain ⟨a, haR, haB⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
    have haI : a < k := (Finset.mem_range.mp haR).trans_le (Nat.sub_le k d)
    have haExact : s a + 2 = M := by
      have hnlt : ¬ s a + 2 < M := fun h => haB (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr haI, h⟩)
      have hle := hlev a haI
      change s a + 2 ≤ M at hle
      omega
    have hpar := hmix a haI (by simpa only [s] using haExact)
    have hzpar : thresholdPrice k q a z % 2 = 1 := by
      rw [thresholdPrice_parity hk haI q z]
      have haFold : a < residue (2 * k) (q z) := by
        have haRange : a < k - d := by simpa [R] using Finset.mem_range.mp haR
        omega
      simp [haFold]
    have hw := thresholdPrice_close_odd hk haI q z
      (show k ≤ d + residue (2*k) (q z) by omega) hzpar
    refine ⟨a, haI, ?_, ⟨z,hw⟩, hpar, by simpa only [s] using haExact⟩
    intro i
    apply thresholdPrice_close_odd hk haI q i (hleft i)
    exact (hpar i z).trans hzpar

#print axioms folded_residue_le
#print axioms residue_eq_folded
#print axioms exists_common_threshold_price
#print axioms exists_centered_threshold

end

end HalfCuts
