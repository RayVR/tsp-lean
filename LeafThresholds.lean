import ArmBudget
import SupportClosure

/-!
# Leaf threshold prices

The sum of the threshold prices in one period equals the leaf length.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def smallThresholdPrice (k q a : ℕ) : ℕ :=
  (if a < q then 1 else 0) + (if 2 * k ≤ q + a then 1 else 0)

/-- The quotient pays two units at each level. The remainder uses the two threshold tests. -/
def thresholdPrice (k : ℕ) (q : V → ℕ) (a : ℕ) (i : V) : ℕ :=
  2 * (q i / (2 * k)) + smallThresholdPrice k (q i % (2 * k)) a

omit [Fintype V] [DecidableEq V] in
/-- The sum of the two threshold prices is at most two times the rounded arm price. -/
private theorem smallThresholdPrice_pair {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (hq : ∀ i, q i < 2 * k) (D : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j)) {a : ℕ} (ha : a < k) (i j : V) :
    smallThresholdPrice k (q i) a + smallThresholdPrice k (q j) a ≤
      2 * armPrice k q D i j := by
  have hqi := hq i
  have hqj := hq j
  obtain ⟨s, hs⟩ := he i j
  have hprice : armPrice k q D i j = s ⌈/⌉ k := by
    simp [armPrice, hs, ← two_mul]
  have hceil : s ≤ k * (s ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).1 le_rfl
  rw [hprice]
  unfold smallThresholdPrice
  by_cases hs0 : s = 0
  · split <;> split <;> split <;> split <;> omega
  by_cases hsk : s ≤ k
  · have hc : 1 ≤ s ⌈/⌉ k := by
      by_contra hn
      have hz : s ⌈/⌉ k = 0 := by omega
      rw [hz, mul_zero] at hceil
      omega
    split <;> split <;> split <;> split <;> omega
  · have hc : 2 ≤ s ⌈/⌉ k := by
      by_contra hn
      have hz : s ⌈/⌉ k = 0 ∨ s ⌈/⌉ k = 1 := by omega
      rcases hz with hz | hz <;> rw [hz] at hceil <;> simp at hceil <;> omega
    split <;> split <;> split <;> split <;> omega

omit [Fintype V] [DecidableEq V] in
/-- The sum of the two threshold prices is at most two times the rounded arm price. -/
theorem thresholdPrice_pair {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (D : V → V → ℕ) (he : ∀ i j, Even (D i j + q i + q j))
    {a : ℕ} (ha : a < k) (i j : V) :
    thresholdPrice k q a i + thresholdPrice k q a j ≤
      2 * armPrice k q D i j := by
  let m := 2 * k
  let r : V → ℕ := fun v => q v % m
  let s : V → ℕ := fun v => q v / m
  have hm : 0 < m := by dsimp [m]; omega
  have hq (v : V) : q v = m * s v + r v := by
    dsimp [m, r, s]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (q v) (2 * k)).symm
  have hr (v : V) : r v < 2 * k := by
    dsimp [r, m]
    exact Nat.mod_lt _ (by omega)
  have her : ∀ u v, Even (D u v + r u + r v) := by
    intro u v
    obtain ⟨w, hw⟩ := he u v
    have hu := hq u
    have hv := hq v
    dsimp [m] at hu hv
    rw [hu, hv] at hw
    ring_nf at hw
    have hle : k * (s u + s v) ≤ w := by
      ring_nf
      omega
    refine ⟨w - k * (s u + s v), ?_⟩
    ring_nf
    omega
  have hsmall := smallThresholdPrice_pair hk r hr D her ha i j
  have hprice : armPrice k q D i j = s i + s j + armPrice k r D i j := by
    obtain ⟨w, hw⟩ := her i j
    have hi := hq i
    have hj := hq j
    unfold armPrice
    have hhalf : (D i j + q i + q j) / 2 = w + k * (s i + s j) := by
      dsimp [m] at hi hj
      rw [hi, hj]
      have htotal : D i j + (2 * k * s i + r i) + (2 * k * s j + r j) =
          2 * (w + k * (s i + s j)) := by
        calc
          _ = (D i j + r i + r j) + 2 * k * (s i + s j) := by ring
          _ = (w + w) + 2 * k * (s i + s j) := by rw [hw]
          _ = _ := by ring
      rw [htotal]
      omega
    have hrem : (D i j + r i + r j) / 2 = w := by
      rw [hw]
      omega
    rw [hhalf, hrem, ceilDiv_add_mul w (s i + s j) k hk]
    omega
  change 2 * s i + smallThresholdPrice k (r i) a +
      (2 * s j + smallThresholdPrice k (r j) a) ≤ _
  calc
    _ = 2 * (s i + s j) +
        (smallThresholdPrice k (r i) a + smallThresholdPrice k (r j) a) := by omega
    _ ≤ 2 * (s i + s j) + 2 * armPrice k r D i j := Nat.add_le_add_left hsmall _
    _ = 2 * armPrice k q D i j := by rw [hprice]; ring

/-- Each threshold level gives a lower bound for the arm objective. -/
theorem SubtourFeasible.thresholdPrice_le {x : V → V → ℝ}
    (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (D : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j)) {a : ℕ} (ha : a < k) :
    (∑ i, (thresholdPrice k q a i : ℝ)) ≤
      objective (fun i j ↦ (armPrice k q D i j : ℝ)) x := by
  let p := thresholdPrice k q a
  have hpoint (i j : V) : ((p i + p j : ℕ) : ℝ) ≤
      (2 * armPrice k q D i j : ℕ) := by
    exact_mod_cast thresholdPrice_pair hk q D he ha i j
  have hmono := objective_mono hx hpoint
  rw [objective_ends hx p] at hmono
  have htwice : objective (fun i j ↦ ((2 * armPrice k q D i j : ℕ) : ℝ)) x =
      2 * objective (fun i j ↦ (armPrice k q D i j : ℝ)) x := by
    convert objective_mul x (fun i j ↦ (armPrice k q D i j : ℝ)) 2 using 1
    norm_num
  rw [htwice] at hmono
  linarith

/-- A threshold parity change gives one more unit. -/
theorem SubtourFeasible.thresholdPrice_parity_le {x : V → V → ℝ}
    (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (D : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j)) {a : ℕ} (ha : a < k)
    (hparity : ∃ i j, thresholdPrice k q a i % 2 ≠ thresholdPrice k q a j % 2) :
    (∑ i, (thresholdPrice k q a i : ℝ)) + 1 ≤
      objective (fun i j ↦ (armPrice k q D i j : ℝ)) x := by
  let p := thresholdPrice k q a
  let C := armPrice k q D
  let r (i j : V) := 2 * C i j - (p i + p j)
  let S := Finset.univ.filter fun i ↦ p i % 2 = 1
  have hpair (i j : V) : p i + p j ≤ 2 * C i j :=
    thresholdPrice_pair hk q D he ha i j
  obtain ⟨u, v, huv⟩ := hparity
  have hmod (i : V) : p i % 2 = 0 ∨ p i % 2 = 1 := by omega
  have hproper : S.Nonempty ∧ S ≠ Finset.univ := by
    have huv' : p u % 2 ≠ p v % 2 := huv
    rcases hmod u with hu | hu <;> rcases hmod v with hv | hv
    · exact (huv' (hu.trans hv.symm)).elim
    · refine ⟨⟨v, by simp [S, hv]⟩, ?_⟩
      intro hS
      have : u ∈ S := hS.symm ▸ Finset.mem_univ u
      simp [S, hu] at this
    · refine ⟨⟨u, by simp [S, hu]⟩, ?_⟩
      intro hS
      have : v ∈ S := hS.symm ▸ Finset.mem_univ v
      simp [S, hv] at this
    · exact (huv' (hu.trans hv.symm)).elim
  have hdelta (i j : V) : delta S i j ≤ (r i j : ℝ) := by
    have hr : p i + p j + r i j = 2 * C i j := by
      dsimp only [r]
      exact Nat.add_sub_of_le (hpair i j)
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [delta, hi, hj]
    · have hpi : p i % 2 = 1 := by simpa [S] using hi
      have hpj : p j % 2 = 0 := by
        rcases hmod j with h | h
        · exact h
        · exact (hj (by simp [S, h])).elim
      have : 1 ≤ r i j := by omega
      simpa [delta, hi, hj] using (show (1 : ℝ) ≤ r i j by exact_mod_cast this)
    · have hpi : p i % 2 = 0 := by
        rcases hmod i with h | h
        · exact h
        · exact (hi (by simp [S, h])).elim
      have hpj : p j % 2 = 1 := by simpa [S] using hj
      have : 1 ≤ r i j := by omega
      simpa [delta, hi, hj] using (show (1 : ℝ) ≤ r i j by exact_mod_cast this)
    · simp [delta, hi, hj]
  have hcut : 2 ≤ objective (fun i j ↦ (r i j : ℝ)) x := by
    have hS := hx.subtour S hproper.1 hproper.2
    rw [← objective_delta hx.symm S] at hS
    exact hS.trans (objective_mono hx hdelta)
  have hrpoint (i j : V) : (r i j : ℝ) =
      2 * (C i j : ℝ) - ((p i + p j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hpair i j)]
    norm_num
  have hrobj : objective (fun i j ↦ (r i j : ℝ)) x =
      2 * objective (fun i j ↦ (C i j : ℝ)) x - 2 * ∑ i, (p i : ℝ) := by
    rw [show (fun i j ↦ (r i j : ℝ)) = fun i j ↦
        2 * (C i j : ℝ) + (-1) * ((p i + p j : ℕ) : ℝ) by
      funext i j
      rw [hrpoint]
      ring,
      objective_add, objective_mul, objective_mul, objective_ends hx p]
    ring
  rw [hrobj] at hcut
  linarith

omit [DecidableEq V] in
/-- The threshold levels count each leaf unit one time. -/
theorem thresholdPrice_sum {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    : (∑ a ∈ Finset.range k, ∑ i, thresholdPrice k q a i) = ∑ i, q i := by
  have hone (i : V) :
      (∑ a ∈ Finset.range k, thresholdPrice k q a i) = q i := by
    let r := q i % (2 * k)
    let s := q i / (2 * k)
    have hr : r < 2 * k := Nat.mod_lt _ (by omega)
    have hq : q i = 2 * k * s + r := by
      dsimp [r, s]
      simpa [Nat.mul_comm] using (Nat.div_add_mod (q i) (2 * k)).symm
    have hfirst : (∑ a ∈ Finset.range k, if a < r then (1 : ℕ) else 0) =
        min k r := by
      rw [Finset.sum_boole]
      have hset : (Finset.range k).filter (fun a ↦ a < r) =
          Finset.range (min k r) := by
        ext a
        simp
      rw [hset, Finset.card_range]
      norm_num
    have hsecond : (∑ a ∈ Finset.range k,
        if 2 * k ≤ r + a then (1 : ℕ) else 0) =
        k - (2 * k - r) := by
      rw [Finset.sum_boole]
      have hset : (Finset.range k).filter (fun a ↦ 2 * k ≤ r + a) =
          Finset.Ico (2 * k - r) k := by
        ext a
        simp
        omega
      rw [hset, Nat.card_Ico]
      norm_num
    change Finset.sum (Finset.range k) (fun x =>
      2 * s + smallThresholdPrice k r x) = q i
    simp only [smallThresholdPrice, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hfirst, hsecond]
    have hq' : q i = 2 * (k * s) + r := by rw [hq]; ring
    rcases le_total r k with h | h
    · rw [min_eq_right h]
      have hz : k - (2 * k - r) = 0 := by omega
      rw [hz]
      rw [hq']
      norm_num
      ring
    · rw [min_eq_left h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      have hdlt : d < k := by omega
      have hinner : 2 * k - r = k - d := by omega
      have heq : k - (2 * k - r) = r - k := by
        rw [hinner, Nat.sub_sub_self hdlt.le, hd, Nat.add_sub_cancel_left]
      rw [heq, Nat.add_sub_of_le h]
      rw [hq']
      norm_num
      ring
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ hone i

/-- A strict average bound selects one uniform-parity threshold level. -/
theorem SubtourFeasible.exists_threshold {x : V → V → ℝ}
    (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k) (q : V → ℕ)
    (D : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j)) (M : ℕ) (hM : 2 ≤ M)
    (hcost : objective (fun i j ↦ (armPrice k q D i j : ℝ)) x < (M : ℝ))
    (hmass : k * (M - 2) < ∑ i, q i) :
    ∃ a < k, (∑ i, thresholdPrice k q a i) + 1 = M ∧
      ∀ i j, thresholdPrice k q a i % 2 = thresholdPrice k q a j % 2 := by
  have hlevel : ∃ a ∈ Finset.range k, M - 2 < ∑ i, thresholdPrice k q a i := by
    by_contra h
    push_neg at h
    have hsum : (∑ a ∈ Finset.range k, ∑ i, thresholdPrice k q a i) ≤
        ∑ a ∈ Finset.range k, (M - 2) :=
      Finset.sum_le_sum fun a ha ↦ h a ha
    have hconst : (∑ a ∈ Finset.range k, (M - 2)) = k * (M - 2) := by simp
    rw [thresholdPrice_sum hk q, hconst] at hsum
    exact (Nat.not_lt_of_ge hsum hmass).elim
  obtain ⟨a, ha, hlarge⟩ := hlevel
  have ha' : a < k := Finset.mem_range.mp ha
  have hbase := HalfCuts.SubtourFeasible.thresholdPrice_le hx hk q D he ha'
  have heq : (∑ i, thresholdPrice k q a i) + 1 = M := by
    have hcast : ((∑ i, thresholdPrice k q a i : ℕ) : ℝ) =
        ∑ i, (thresholdPrice k q a i : ℝ) := by norm_cast
    have hlt : ((∑ i, thresholdPrice k q a i : ℕ) : ℝ) < M := by
      rw [hcast]
      exact hbase.trans_lt hcost
    have hlt' : (∑ i, thresholdPrice k q a i) < M := by exact_mod_cast hlt
    omega
  refine ⟨a, ha', heq, ?_⟩
  intro i j
  by_contra hij
  have hstrong := HalfCuts.SubtourFeasible.thresholdPrice_parity_le
    hx hk q D he ha' ⟨i, j, hij⟩
  have := hstrong.trans_lt hcost
  rw [← heq] at this
  norm_num at this

#print axioms thresholdPrice_pair
#print axioms SubtourFeasible.thresholdPrice_le
#print axioms SubtourFeasible.thresholdPrice_parity_le
#print axioms thresholdPrice_sum
#print axioms SubtourFeasible.exists_threshold

end

end HalfCuts
