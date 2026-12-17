import CombGap
import PairCycle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max

namespace PrismRecovery
open Finset

section BasePrism

variable {I : Type*} [DecidableEq I]

/-- The rational prism cost on `I × Bool`.
A layer change costs one. A column change costs three. -/
def baseCost (u v : I × Bool) : ℚ :=
  (if u.2 = v.2 then 0 else 1) + 3 * (if u.1 = v.1 then 0 else 1)

theorem baseCost_symm (u v : I × Bool) : baseCost u v = baseCost v u := by
  simp only [baseCost, eq_comm (a := u.1), eq_comm (a := u.2)]

@[simp] theorem baseCost_self (u : I × Bool) : baseCost u u = 0 := by
  simp [baseCost]

/-- The real cast of `baseCost` equals `CombGap.cost`. -/
theorem baseCost_cast_eq (u v : I × Bool) :
    (baseCost u v : ℝ) = CombGap.cost u v := by
  unfold baseCost CombGap.cost
  split_ifs <;> norm_num

theorem baseCost_same_col {u v : I × Bool} (hne : u ≠ v) (hcol : u.1 = v.1) :
    baseCost u v = 1 := by
  have hrow : u.2 ≠ v.2 := fun h => hne (Prod.ext hcol h)
  simp [baseCost, hcol, hrow]

theorem baseCost_same_layer {u v : I × Bool} (hcol : u.1 ≠ v.1) (hrow : u.2 = v.2) :
    baseCost u v = 3 := by
  simp [baseCost, hcol, hrow]

theorem baseCost_opp_layer {u v : I × Bool} (hcol : u.1 ≠ v.1) (hrow : u.2 ≠ v.2) :
    baseCost u v = 4 := by
  simp [baseCost, hcol, hrow]
  norm_num

/-- The off-diagonal row sum of `baseCost` is constant for all vertices. -/
theorem baseCost_rowOff_sum [Fintype I] (u : I × Bool) :
    ∑ v ∈ (univ : Finset (I × Bool)).erase u, baseCost u v =
      7 * (Fintype.card I : ℚ) - 6 := by
  have hdiag : ∑ v ∈ (univ : Finset (I × Bool)).erase u, baseCost u v =
      ∑ v : I × Bool, baseCost u v := by
    rw [← add_sum_erase univ (fun v => baseCost u v) (mem_univ u), baseCost_self, zero_add]
  rw [hdiag, Fintype.sum_prod_type]
  have hinner (j : I) :
      (∑ b : Bool, baseCost u (j, b)) = if u.1 = j then 1 else 7 := by
    rcases u with ⟨i, bu⟩
    cases bu <;> by_cases hij : i = j <;> simp [Fintype.sum_bool, baseCost, hij] <;> norm_num
  simp_rw [hinner]
  rw [← add_sum_erase univ (fun j : I => if u.1 = j then (1 : ℚ) else 7) (mem_univ u.1)]
  have hrest : ∑ j ∈ univ.erase u.1, (if u.1 = j then (1 : ℚ) else 7) =
      ∑ _j ∈ univ.erase u.1, (7 : ℚ) := by
    refine sum_congr rfl fun j hj => ?_
    have hne : u.1 ≠ j := (mem_erase.mp hj).1.symm
    simp [hne]
  rw [if_pos rfl, hrest, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ u.1), card_univ]
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨u.1⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]
  ring

end BasePrism

section ShiftedPrism

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A cost matrix `c` is a relabeled and potential-shifted prism with equivalence `e`
and vertex potential `q`. -/
def IsShiftedPrism (e : V ≃ I × Bool) (q : V → ℚ) (c : V → V → ℚ) : Prop :=
  ∀ u v : V, u ≠ v → c u v = baseCost (e u) (e v) + q u + q v

omit [Fintype V] [Fintype I] in
theorem IsShiftedPrism.symm {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (u v : V) : c u v = c v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [h u v huv, h v u (Ne.symm huv), baseCost_symm]
    ring

omit [DecidableEq V] in
theorem IsShiftedPrism.card_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (_h : IsShiftedPrism e q c) :
    Fintype.card V = 2 * Fintype.card I := by
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- Add all off-diagonal costs in row `u`. -/
def rowOff (c : V → V → ℚ) (u : V) : ℚ :=
  ∑ v ∈ (univ : Finset V).erase u, c u v

/-- Calculate the off-diagonal score for `u` and `v`. -/
def score (c : V → V → ℚ) (u v : V) : ℚ :=
  ((Fintype.card V : ℚ) - 2) * c u v - rowOff c u - rowOff c v

/-- Constant offset in the recovered score identity. -/
def scoreOffset (I : Type*) [Fintype I] (q : V → ℚ) : ℚ :=
  -2 * (7 * (Fintype.card I : ℚ) - 6) - 2 * ∑ w : V, q w

/-- Each off-diagonal row sum equals the sum of the prism constant, the total potential,
and the scaled local potential. -/
theorem rowOff_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (u : V) :
    rowOff c u = (7 * (Fintype.card I : ℚ) - 6) + (∑ w : V, q w) +
      ((Fintype.card V : ℚ) - 2) * q u := by
  unfold rowOff
  have hsum : ∑ v ∈ (univ : Finset V).erase u, c u v =
      ∑ v ∈ (univ : Finset V).erase u, (baseCost (e u) (e v) + q u + q v) := by
    refine sum_congr rfl fun v hv => h u v (mem_erase.mp hv).1.symm
  rw [hsum, sum_add_distrib, sum_add_distrib]
  have hbase : ∑ v ∈ (univ : Finset V).erase u, baseCost (e u) (e v) =
      7 * (Fintype.card I : ℚ) - 6 := by
    have himg : ((univ : Finset V).erase u).image e = (univ : Finset (I × Bool)).erase (e u) := by
      ext y
      simp only [mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨v, hvu, rfl⟩
        exact fun heq => hvu (e.injective heq)
      · intro hy
        refine ⟨e.symm y, fun heq => hy ?_, e.apply_symm_apply y⟩
        have := congrArg e heq
        simpa using this
    rw [← baseCost_rowOff_sum (e u), ← himg, sum_image (fun a _ b _ hab => e.injective hab)]
  have hconst : ∑ _v ∈ (univ : Finset V).erase u, q u =
      ((Fintype.card V : ℚ) - 1) * q u := by
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ u), card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hq : ∑ v ∈ (univ : Finset V).erase u, q v = (∑ w : V, q w) - q u := by
    rw [← add_sum_erase univ q (mem_univ u)]
    ring
  rw [hbase, hconst, hq]
  ring

/-- Off the diagonal, `score c u v` equals `(n - 2) * baseCost (e u) (e v)` plus a constant. -/
theorem score_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) {u v : V} (huv : u ≠ v) :
    score c u v = ((Fintype.card V : ℚ) - 2) * baseCost (e u) (e v) + scoreOffset I q := by
  unfold score scoreOffset
  rw [h u v huv, rowOff_eq h u, rowOff_eq h v]
  ring

/-- The set of all off-diagonal scores of `c`. -/
def offDiagScores (c : V → V → ℚ) : Finset ℚ :=
  (univ : Finset V).offDiag.image (fun p => score c p.1 p.2)

/-- The minimum off-diagonal score of `c`. -/
def minScore (c : V → V → ℚ) : WithTop ℚ :=
  (offDiagScores c).min

/-- The second smallest off-diagonal score of `c`. -/
def midScore (c : V → V → ℚ) : WithTop ℚ :=
  ((offDiagScores c).filter fun (s : ℚ) => minScore c < (s : WithTop ℚ)).min

/-- Test if `u` and `v` are in the minimum score class. -/
def isRecoveredPair (c : V → V → ℚ) (u v : V) : Bool :=
  decide (u ≠ v ∧ (score c u v : WithTop ℚ) = minScore c)

/-- Test if distinct vertices `u` and `v` are in the middle score class. -/
def isOffDiagSameLayer (c : V → V → ℚ) (u v : V) : Bool :=
  decide (u ≠ v ∧ (score c u v : WithTop ℚ) = midScore c)

/-- Test if `u` and `v` are in the same recovered layer. -/
def isSameLayer (c : V → V → ℚ) (u v : V) : Bool :=
  decide (u = v ∨ (score c u v : WithTop ℚ) = midScore c)

omit [DecidableEq V] in
private theorem card_sub_two_pos {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) :
    (0 : ℚ) < (Fintype.card V : ℚ) - 2 := by
  have hn : 6 ≤ Fintype.card V := by
    rw [h.card_eq]
    omega
  have hq : (6 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
  linarith

/-- A shifted prism with three or more columns gives three off-diagonal score values. -/
theorem offDiagScores_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) :
    let d : ℚ := (Fintype.card V : ℚ) - 2
    let K : ℚ := scoreOffset I q
    offDiagScores c = {d + K, 3 * d + K, 4 * d + K} := by
  intro d K
  have h1lt : 1 < Fintype.card I := by omega
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  ext x
  simp only [offDiagScores, mem_image, mem_offDiag, mem_univ, true_and,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    rw [score_eq h huv]
    by_cases hcol : (e u).1 = (e v).1
    · left
      rw [baseCost_same_col (fun heq => huv (e.injective heq)) hcol]
      ring
    · by_cases hrow : (e u).2 = (e v).2
      · right; left
        rw [baseCost_same_layer hcol hrow]
        ring
      · right; right
        rw [baseCost_opp_layer hcol hrow]
        ring
  · rintro (rfl | rfl | rfl)
    · refine ⟨(e.symm (i₀, false), e.symm (i₀, true)), ?_, ?_⟩
      · intro heq
        have := e.symm.injective heq
        simp at this
      · rw [score_eq h (by intro heq; have := e.symm.injective heq; simp at this)]
        simp [baseCost, d, K]
    · refine ⟨(e.symm (i₀, false), e.symm (j₀, false)), ?_, ?_⟩
      · intro heq
        have := congrArg Prod.fst (e.symm.injective heq)
        exact hij₀ this
      · rw [score_eq h (by intro heq; exact hij₀ (congrArg Prod.fst (e.symm.injective heq)))]
        simp [baseCost, hij₀, d, K]
        ring
    · refine ⟨(e.symm (i₀, false), e.symm (j₀, true)), ?_, ?_⟩
      · intro heq
        have := congrArg Prod.fst (e.symm.injective heq)
        exact hij₀ this
      · rw [score_eq h (by intro heq; exact hij₀ (congrArg Prod.fst (e.symm.injective heq)))]
        simp [baseCost, hij₀, d, K]
        ring

/-- The minimum off-diagonal score equals the same-column class value. -/
theorem minScore_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) :
    minScore c = (((Fintype.card V : ℚ) - 2) + scoreOffset I q : ℚ) := by
  set d : ℚ := (Fintype.card V : ℚ) - 2
  set K : ℚ := scoreOffset I q
  have hd : 0 < d := card_sub_two_pos h hp
  unfold minScore
  rw [offDiagScores_eq h hp]
  apply le_antisymm
  · exact Finset.min_le (by simp [d, K])
  · apply Finset.le_min
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;>
      exact WithTop.coe_le_coe.mpr (by dsimp only [d, K] at hd ⊢; linarith)

/-- The middle off-diagonal score equals the value of the same-layer class. -/
theorem midScore_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) :
    midScore c = (3 * ((Fintype.card V : ℚ) - 2) + scoreOffset I q : ℚ) := by
  set d : ℚ := (Fintype.card V : ℚ) - 2
  set K : ℚ := scoreOffset I q
  have hd : 0 < d := card_sub_two_pos h hp
  unfold midScore
  rw [offDiagScores_eq h hp, minScore_eq h hp]
  have hfilt : ({d + K, 3 * d + K, 4 * d + K} : Finset ℚ).filter
      (fun (s : ℚ) => ((d + K : ℚ) : WithTop ℚ) < (s : WithTop ℚ)) = {3 * d + K, 4 * d + K} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton, WithTop.coe_lt_coe]
    constructor
    · rintro ⟨rfl | rfl | rfl, hlt⟩
      · linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by linarith⟩
      · exact ⟨Or.inr (Or.inr rfl), by linarith⟩
  change (({d + K, 3 * d + K, 4 * d + K} : Finset ℚ).filter
      (fun (s : ℚ) => ((d + K : ℚ) : WithTop ℚ) < (s : WithTop ℚ))).min = _
  rw [hfilt]
  apply le_antisymm
  · exact Finset.min_le (by simp [d, K])
  · apply Finset.le_min
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> exact WithTop.coe_le_coe.mpr (by linarith)

/-- The minimum off-diagonal class recovers column pairs. -/
theorem isRecoveredPair_eq_true_iff {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u v : V) :
    isRecoveredPair c u v = true ↔ u ≠ v ∧ (e u).1 = (e v).1 := by
  have hd : (0 : ℚ) < (Fintype.card V : ℚ) - 2 := card_sub_two_pos h hp
  simp only [isRecoveredPair, decide_eq_true_eq, minScore_eq h hp, WithTop.coe_eq_coe]
  constructor
  · rintro ⟨huv, hsc⟩
    refine ⟨huv, ?_⟩
    rw [score_eq h huv] at hsc
    by_contra hcol
    by_cases hrow : (e u).2 = (e v).2
    · rw [baseCost_same_layer hcol hrow] at hsc; linarith
    · rw [baseCost_opp_layer hcol hrow] at hsc; linarith
  · rintro ⟨huv, hcol⟩
    refine ⟨huv, ?_⟩
    rw [score_eq h huv, baseCost_same_col (fun heq => huv (e.injective heq)) hcol]
    ring

/-- The minimum off-diagonal class identifies opposite vertices in the same column. -/
theorem isRecoveredPair_iff_coords {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u v : V) :
    isRecoveredPair c u v = true ↔ (e u).1 = (e v).1 ∧ (e u).2 = !(e v).2 := by
  rw [isRecoveredPair_eq_true_iff h hp]
  constructor
  · rintro ⟨huv, hcol⟩
    refine ⟨hcol, ?_⟩
    have hne : (e u).2 ≠ (e v).2 := fun hrow => huv (e.injective (Prod.ext hcol hrow))
    cases h1 : (e u).2 <;> cases h2 : (e v).2 <;> simp_all
  · rintro ⟨hcol, hrow⟩
    refine ⟨?_, hcol⟩
    intro heq
    rw [heq] at hrow
    cases h2 : (e v).2 <;> simp [h2] at hrow

/-- The middle off-diagonal class recovers distinct vertices in the same layer. -/
theorem isOffDiagSameLayer_eq_true_iff {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u v : V) :
    isOffDiagSameLayer c u v = true ↔ (e u).1 ≠ (e v).1 ∧ (e u).2 = (e v).2 := by
  have hd : (0 : ℚ) < (Fintype.card V : ℚ) - 2 := card_sub_two_pos h hp
  simp only [isOffDiagSameLayer, decide_eq_true_eq, midScore_eq h hp, WithTop.coe_eq_coe]
  constructor
  · rintro ⟨huv, hsc⟩
    rw [score_eq h huv] at hsc
    by_cases hcol : (e u).1 = (e v).1
    · rw [baseCost_same_col (fun heq => huv (e.injective heq)) hcol] at hsc; linarith
    · by_cases hrow : (e u).2 = (e v).2
      · exact ⟨hcol, hrow⟩
      · rw [baseCost_opp_layer hcol hrow] at hsc; linarith
  · rintro ⟨hcol, hrow⟩
    have huv : u ≠ v := fun heq => hcol (by rw [heq])
    refine ⟨huv, ?_⟩
    rw [score_eq h huv, baseCost_same_layer hcol hrow]
    ring

/-- Equality and the middle score class determine the layer relation. -/
theorem isSameLayer_eq_true_iff {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u v : V) :
    isSameLayer c u v = true ↔ (e u).2 = (e v).2 := by
  by_cases huv : u = v
  · subst huv
    simp [isSameLayer]
  · have heq : isSameLayer c u v = isOffDiagSameLayer c u v := by
      simp [isSameLayer, isOffDiagSameLayer, huv]
    rw [heq, isOffDiagSameLayer_eq_true_iff h hp]
    constructor
    · exact fun h' => h'.2
    · intro hrow
      refine ⟨fun hcol => huv (e.injective (Prod.ext hcol hrow)), hrow⟩

end ShiftedPrism

section OrderedRecovery

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The list contains all vertices of `V` in sorted order. -/
def vertices (V : Type*) [LinearOrder V] [Fintype V] : List V :=
  (univ : Finset V).sort (· ≤ ·)

theorem mem_vertices (v : V) : v ∈ vertices V := by
  simp [vertices]

theorem vertices_nodup : (vertices V).Nodup :=
  sort_nodup (· ≤ ·) univ

theorem vertices_length : (vertices V).length = Fintype.card V := by
  simp [vertices]

/-- Find the unique vertex in the same recovered column as `u`. -/
def partner? (c : V → V → ℚ) (u : V) : Option V :=
  (vertices V).find? (fun v => isRecoveredPair c u v)

/-- The result is the column partner of `u`, or `u` if no partner exists. -/
def partner (c : V → V → ℚ) (u : V) : V :=
  (partner? c u).getD u

/-- The list starts with `u` and contains all vertices in its layer. -/
def anchorLayer (c : V → V → ℚ) (a : V) : List V :=
  a :: (((univ : Finset V).erase a).sort (· ≤ ·)).filter (fun v => isSameLayer c a v)

/-- Make ordered column pairs from anchor `a`.
Each pair puts the anchor-layer vertex first and its partner second. -/
def orderedPairs (c : V → V → ℚ) (a : V) : List (V × V) :=
  (anchorLayer c a).map (fun v => (v, partner c v))

/-- The first pair in `orderedPairs c a` starts with the anchor `a`. -/
theorem orderedPairs_head (c : V → V → ℚ) (a : V) :
    ∃ rest : List (V × V), orderedPairs c a = (a, partner c a) :: rest :=
  ⟨_, rfl⟩

/-- Expand a list of vertex pairs into a list of vertices. -/
def flattenPairs (ps : List (V × V)) : List V :=
  ps.flatMap fun p => [p.1, p.2]

omit [LinearOrder V] [Fintype V] in
theorem flattenPairs_length (ps : List (V × V)) :
    (flattenPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [flattenPairs]
  | cons p ps ih =>
    simp [flattenPairs] at ih ⊢
    omega

omit [LinearOrder V] [Fintype V] in
theorem flattenPairs_getElem_even (ps : List (V × V)) (k : ℕ) (hk : k < ps.length) :
    (flattenPairs ps)[2 * k]'(by rw [flattenPairs_length]; omega) = (ps[k]'hk).1 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < ps.length := by simpa using hk
      simpa [flattenPairs, Nat.mul_succ] using ih k hk'

omit [LinearOrder V] [Fintype V] in
theorem flattenPairs_getElem_odd (ps : List (V × V)) (k : ℕ) (hk : k < ps.length) :
    (flattenPairs ps)[2 * k + 1]'(by rw [flattenPairs_length]; omega) = (ps[k]'hk).2 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < ps.length := by simpa using hk
      simpa [flattenPairs, Nat.mul_succ] using ih k hk'

section OrderedRecoveryCorrectness

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- On a shifted prism, `partner?` returns the opposite vertex in the same hidden column. -/
theorem partner?_eq_some {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u : V) :
    partner? c u = some (e.symm ((e u).1, !(e u).2)) := by
  let w : V := e.symm ((e u).1, !(e u).2)
  have hw : isRecoveredPair c u w = true := by
    rw [isRecoveredPair_iff_coords h hp]
    simp [w]
  cases hf : partner? c u with
  | none =>
    have hnone := List.find?_eq_none.mp hf w (mem_vertices w)
    exact False.elim (hnone hw)
  | some v =>
    have hv : isRecoveredPair c u v = true := List.find?_some hf
    obtain ⟨hcol, hrow⟩ := (isRecoveredPair_iff_coords h hp u v).mp hv
    have hev : e v = ((e u).1, !(e u).2) := by
      refine Prod.ext hcol.symm ?_
      cases h1 : (e u).2 <;> cases h2 : (e v).2 <;> simp_all
    have hvw : v = w := by
      apply e.injective
      simp [w, hev]
    rw [hvw]

/-- On a shifted prism, `partner c u` equals `e.symm ((e u).1, !(e u).2)`. -/
theorem partner_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u : V) :
    partner c u = e.symm ((e u).1, !(e u).2) := by
  simp [partner, partner?_eq_some h hp u]

theorem partner_involutive {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u : V) :
    partner c (partner c u) = u := by
  rw [partner_eq h hp, partner_eq h hp]
  simp

theorem mem_anchorLayer_iff {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (a v : V) :
    v ∈ anchorLayer c a ↔ (e v).2 = (e a).2 := by
  simp only [anchorLayer, List.mem_cons, List.mem_filter, mem_sort, mem_erase, mem_univ,
    and_true, isSameLayer_eq_true_iff h hp]
  constructor
  · rintro (rfl | ⟨_, hrow⟩)
    · rfl
    · exact hrow.symm
  · intro hrow
    by_cases hva : v = a
    · exact Or.inl hva
    · exact Or.inr ⟨hva, hrow.symm⟩

theorem anchorLayer_nodup (c : V → V → ℚ) (a : V) : (anchorLayer c a).Nodup := by
  rw [anchorLayer, List.nodup_cons]
  refine ⟨?_, (sort_nodup (· ≤ ·) ((univ : Finset V).erase a)).filter _⟩
  simp

/-- The projection of `orderedPairs c a` to the first hidden coordinate is a complete column order. -/
theorem orderedPairs_isColumnOrder {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (a : V) :
    PairCycle.IsColumnOrder ((orderedPairs c a).map fun p => (e p.1).1) := by
  have hmap : ((orderedPairs c a).map fun p => (e p.1).1) =
      (anchorLayer c a).map fun v => (e v).1 := by
    simp [orderedPairs, List.map_map]
  rw [hmap]
  refine ⟨?_, ?_, ?_⟩
  · simp [anchorLayer]
  · refine (anchorLayer_nodup c a).map_on ?_
    intro u hu v hv hcol
    have hurow := (mem_anchorLayer_iff h hp a u).mp hu
    have hvrow := (mem_anchorLayer_iff h hp a v).mp hv
    exact e.injective (Prod.ext hcol (hurow.trans hvrow.symm))
  · intro i
    refine List.mem_map.mpr ⟨e.symm (i, (e a).2), ?_, by simp⟩
    rw [mem_anchorLayer_iff h hp]
    simp

/-- The two endpoints of each ordered pair give the same column order. -/
theorem orderedPairs_snd_cols_eq {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (a : V) :
    ((orderedPairs c a).map fun p => (e p.2).1) =
      (orderedPairs c a).map fun p => (e p.1).1 := by
  simp only [orderedPairs, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp [partner_eq h hp]

/-- Each pair in `orderedPairs c a` has the recovered column match and anchor orientation. -/
theorem orderedPairs_orientation {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (a : V)
    {p : V × V} (hmem : p ∈ orderedPairs c a) :
    (e p.1).1 = (e p.2).1 ∧ (e p.1).2 = (e a).2 ∧ (e p.2).2 = !(e a).2 := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
  have hvrow : (e v).2 = (e a).2 := (mem_anchorLayer_iff h hp a v).mp hv
  simp [partner_eq h hp, hvrow]

/-- Each pair in `orderedPairs c a` passes the executable pair and layer predicates. -/
theorem orderedPairs_predicates {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (a : V)
    {p : V × V} (hmem : p ∈ orderedPairs c a) :
    p.2 = partner c p.1 ∧
    isRecoveredPair c p.1 p.2 = true ∧
    isSameLayer c a p.1 = true ∧
    isSameLayer c a p.2 = false := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
  have hvrow : (e v).2 = (e a).2 := (mem_anchorLayer_iff h hp a v).mp hv
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [isRecoveredPair_iff_coords h hp]
    simp [partner_eq h hp]
  · rw [isSameLayer_eq_true_iff h hp]
    exact hvrow.symm
  · rw [Bool.eq_false_iff, ne_eq, isSameLayer_eq_true_iff h hp]
    simp only [partner_eq h hp, Equiv.apply_symm_apply, hvrow]
    cases (e a).2 <;> simp

theorem orderedPairs_length {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (a : V) :
    (orderedPairs c a).length = Fintype.card I := by
  have hord := orderedPairs_isColumnOrder h hp a
  have hfin : ((orderedPairs c a).map fun p => (e p.1).1).toFinset = univ := by
    ext i
    simp [hord.2.2 i]
  have hlen := List.toFinset_card_of_nodup hord.2.1
  rw [hfin, card_univ, List.length_map] at hlen
  exact hlen.symm

theorem orderedPairs_flatten_nodup {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (a : V) :
    (flattenPairs (orderedPairs c a)).Nodup := by
  rw [flattenPairs, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro p hmem
    obtain ⟨_, h1, h2⟩ := orderedPairs_orientation h hp a hmem
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil,
      not_false_eq_true, and_true]
    intro heq
    rw [heq, h2] at h1
    cases hb : (e a).2 <;> simp [hb] at h1
  · have hnd : ((orderedPairs c a).map fun p => (e p.1).1).Nodup :=
      (orderedPairs_isColumnOrder h hp a).2.1
    have hpnd : (orderedPairs c a).Nodup :=
      (anchorLayer_nodup c a).map fun u v heq => (Prod.mk.inj heq).1
    rw [List.nodup_map_iff_inj_on hpnd] at hnd
    refine hpnd.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne x hx₁ hx₂ => ?_
    obtain ⟨hc₁, _, _⟩ := orderedPairs_orientation h hp a hp₁
    obtain ⟨hc₂, _, _⟩ := orderedPairs_orientation h hp a hp₂
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx₁ hx₂
    have hcol : (e p₁.1).1 = (e p₂.1).1 := by
      rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
      · rw [← hx₁, hx₂]
      · rw [← hx₁, hx₂, hc₂]
      · rw [hc₁, ← hx₁, hx₂]
      · rw [hc₁, ← hx₁, hx₂, hc₂]
    exact hne (hnd p₁ hp₁ p₂ hp₂ hcol)

end OrderedRecoveryCorrectness

end OrderedRecovery

section Recognition

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The off-diagonal row sums of `c` determine the vertex potentials. -/
def recoveredPotential (c : V → V → ℚ) (u : V) : ℚ :=
  let n : ℚ := Fintype.card V
  let R : ℚ := 7 * (n / 2) - 6
  let S : ℚ := ∑ w : V, rowOff c w
  let Q : ℚ := (S - n * R) / (2 * (n - 1))
  (rowOff c u - R - Q) / (n - 2)

/-- For a shifted prism with three or more columns, the calculated potential equals `q`. -/
theorem recoveredPotential_eq {I : Type*} [Fintype I] [DecidableEq I]
    {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (u : V) :
    recoveredPotential c u = q u := by
  unfold recoveredPotential
  dsimp only
  set n : ℚ := (Fintype.card V : ℚ)
  set p : ℚ := (Fintype.card I : ℚ)
  set Q₀ : ℚ := ∑ w : V, q w
  have hn_eq : n = 2 * p := by
    change (Fintype.card V : ℚ) = 2 * (Fintype.card I : ℚ)
    exact_mod_cast h.card_eq
  have hp_ge : (3 : ℚ) ≤ p := by
    change (3 : ℚ) ≤ (Fintype.card I : ℚ)
    exact_mod_cast hp
  have hhalf : n / 2 = p := by rw [hn_eq]; ring
  have hrow (w : V) : rowOff c w = (7 * p - 6) + Q₀ + (n - 2) * q w := rowOff_eq h w
  have hS : ∑ w : V, rowOff c w = n * (7 * p - 6) + 2 * (n - 1) * Q₀ := by
    simp_rw [hrow]
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
      sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
    change n * (7 * p - 6) + n * Q₀ + (n - 2) * Q₀ = _
    ring
  have hne1 : 2 * (n - 1) ≠ 0 := by linarith
  have hne2 : n - 2 ≠ 0 := by linarith
  rw [hhalf, hS]
  have hQ : (n * (7 * p - 6) + 2 * (n - 1) * Q₀ - n * (7 * p - 6)) / (2 * (n - 1)) = Q₀ := by
    field_simp [hne1]
  rw [hQ, hrow u]
  field_simp [hne2]
  ring

/-- The list of `p` ordered pairs determines the vertex at `(k, b) : Fin p × Bool`. -/
def decodePair {p : ℕ} (ps : List (V × V)) (hlen : ps.length = p) (x : Fin p × Bool) : V :=
  let pair := ps[x.1.val]'(by omega)
  if x.2 then pair.2 else pair.1

omit [LinearOrder V] [Fintype V] in
theorem decodePair_injective {p : ℕ} (ps : List (V × V)) (hlen : ps.length = p)
    (hnd : (flattenPairs ps).Nodup) :
    Function.Injective (decodePair ps hlen) := by
  intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
  let idx : Fin p × Bool → ℕ := fun x => 2 * x.1.val + if x.2 then 1 else 0
  have hlt (x : Fin p × Bool) : idx x < (flattenPairs ps).length := by
    rcases x with ⟨k, b⟩
    rw [flattenPairs_length, hlen]
    have hk := k.isLt
    cases b with
    | false => simp [idx]
    | true => simp [idx]; omega
  have hget (x : Fin p × Bool) :
      (flattenPairs ps)[idx x]'(hlt x) = decodePair ps hlen x := by
    rcases x with ⟨k, b⟩
    have hk : k.val < ps.length := by omega
    cases b with
    | false =>
      simpa [idx, decodePair] using flattenPairs_getElem_even ps k.val hk
    | true =>
      simpa [idx, decodePair] using flattenPairs_getElem_odd ps k.val hk
  have hflat : (flattenPairs ps)[idx (k₁, b₁)]'(hlt (k₁, b₁)) =
      (flattenPairs ps)[idx (k₂, b₂)]'(hlt (k₂, b₂)) := by
    rw [hget, hget, heq]
  have hidx : idx (k₁, b₁) = idx (k₂, b₂) := (List.Nodup.getElem_inj_iff hnd).mp hflat
  have hkb : k₁.val = k₂.val ∧ b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp [idx] at hidx ⊢ <;> omega
  exact Prod.ext (Fin.ext hkb.1) hkb.2

/-- Executable recognizer for relabeled and potential-shifted prisms with three or more columns. -/
def isPrism (c : V → V → ℚ) : Bool :=
  let n := Fintype.card V
  let p := n / 2
  if 6 ≤ n ∧ n % 2 = 0 then
    match vertices V with
    | [] => false
    | a :: _ =>
      let ps := orderedPairs c a
      if hlen : ps.length = p then
        decide ((flattenPairs ps).Nodup ∧
          ∀ x y : Fin p × Bool, x ≠ y →
            c (decodePair ps hlen x) (decodePair ps hlen y) =
              baseCost x y +
              recoveredPotential c (decodePair ps hlen x) +
              recoveredPotential c (decodePair ps hlen y))
      else false
  else false

/-- Executable recognizer for relabeled and potential-shifted odd prisms with three or more columns. -/
def isOddPrism (c : V → V → ℚ) : Bool :=
  decide ((Fintype.card V / 2) % 2 = 1) && isPrism c

/-- Each relabeled and shifted prism with three or more columns passes `isPrism`. -/
theorem isPrism_of_isShiftedPrism {I : Type*} [Fintype I] [DecidableEq I]
    {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) :
    isPrism c = true := by
  have hcard : Fintype.card V = 2 * Fintype.card I := h.card_eq
  have hn6 : 6 ≤ Fintype.card V := by omega
  have hmod : Fintype.card V % 2 = 0 := by omega
  have hp_eq : Fintype.card V / 2 = Fintype.card I := by omega
  unfold isPrism
  simp only [hn6, hmod, and_self, ↓reduceIte]
  cases hv : vertices V with
  | nil =>
    have hlen := vertices_length (V := V)
    rw [hv, List.length_nil] at hlen
    omega
  | cons a rest =>
    simp only
    have hlen : (orderedPairs c a).length = Fintype.card V / 2 := by
      rw [orderedPairs_length h hp a, hp_eq]
    rw [dif_pos hlen, decide_eq_true_eq]
    have hnd := orderedPairs_flatten_nodup h hp a
    refine ⟨hnd, ?_⟩
    intro x y hxy
    have hne : decodePair (orderedPairs c a) hlen x ≠ decodePair (orderedPairs c a) hlen y :=
      fun heq => hxy (decodePair_injective (orderedPairs c a) hlen hnd heq)
    rw [h _ _ hne, recoveredPotential_eq h hp, recoveredPotential_eq h hp]
    congr 2
    have hcols_nd : ((orderedPairs c a).map fun p => (e p.1).1).Nodup :=
      (orderedPairs_isColumnOrder h hp a).2.1
    have hcoord (z : Fin (Fintype.card V / 2) × Bool) :
        (e (decodePair (orderedPairs c a) hlen z)).1 =
          (e ((orderedPairs c a)[z.1.val]'(by omega)).1).1 ∧
        (e (decodePair (orderedPairs c a) hlen z)).2 =
          if z.2 then !(e a).2 else (e a).2 := by
      have hmem : (orderedPairs c a)[z.1.val]'(by omega) ∈ orderedPairs c a :=
        List.getElem_mem (by omega)
      obtain ⟨hcol, h1, h2⟩ := orderedPairs_orientation h hp a hmem
      rcases z with ⟨k, b⟩
      cases b with
      | false =>
        simp [decodePair, h1]
      | true =>
        simp [decodePair, hcol.symm, h2]
    obtain ⟨hx1, hx2⟩ := hcoord x
    obtain ⟨hy1, hy2⟩ := hcoord y
    have hfst : (e (decodePair (orderedPairs c a) hlen x)).1 =
        (e (decodePair (orderedPairs c a) hlen y)).1 ↔ x.1 = y.1 := by
      rw [hx1, hy1]
      have hmap_x : ((orderedPairs c a).map fun p => (e p.1).1)[x.1.val]'(by
          rw [List.length_map]; omega) = (e ((orderedPairs c a)[x.1.val]'(by omega)).1).1 :=
        List.getElem_map _
      have hmap_y : ((orderedPairs c a).map fun p => (e p.1).1)[y.1.val]'(by
          rw [List.length_map]; omega) = (e ((orderedPairs c a)[y.1.val]'(by omega)).1).1 :=
        List.getElem_map _
      rw [← hmap_x, ← hmap_y, List.Nodup.getElem_inj_iff hcols_nd]
      exact Fin.val_inj
    have hsnd : (e (decodePair (orderedPairs c a) hlen x)).2 =
        (e (decodePair (orderedPairs c a) hlen y)).2 ↔ x.2 = y.2 := by
      rw [hx2, hy2]
      cases x.2 <;> cases y.2 <;> cases (e a).2 <;> simp
    unfold baseCost
    simp only [hfst, hsnd]

/-- The accepted family consists of the relabeled and shifted prisms with three or more columns. -/
theorem isPrism_eq_true_iff (c : V → V → ℚ) :
    isPrism c = true ↔
      ∃ p : ℕ, 3 ≤ p ∧ ∃ (e : V ≃ Fin p × Bool) (q : V → ℚ), IsShiftedPrism e q c := by
  constructor
  · intro htrue
    unfold isPrism at htrue
    dsimp only at htrue
    split_ifs at htrue with hsz
    rcases hsz with ⟨hn6, hmod⟩
    cases hv : vertices V with
    | nil => simp [hv] at htrue
    | cons a rest =>
      simp only [hv] at htrue
      split_ifs at htrue with hlen
      rw [decide_eq_true_eq] at htrue
      rcases htrue with ⟨hnd, hcheck⟩
      set p := Fintype.card V / 2
      have hp3 : 3 ≤ p := by omega
      have hcard : Fintype.card (Fin p × Bool) = Fintype.card V := by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega
      have hinj := decodePair_injective (orderedPairs c a) hlen hnd
      have hbij : Function.Bijective (decodePair (orderedPairs c a) hlen) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
      let e : V ≃ Fin p × Bool := (Equiv.ofBijective _ hbij).symm
      refine ⟨p, hp3, e, recoveredPotential c, ?_⟩
      intro u v huv
      have hxy : e u ≠ e v := fun heq => huv (e.injective heq)
      have hspec := hcheck (e u) (e v) hxy
      have hdu : decodePair (orderedPairs c a) hlen (e u) = u :=
        (Equiv.ofBijective _ hbij).apply_symm_apply u
      have hdv : decodePair (orderedPairs c a) hlen (e v) = v :=
        (Equiv.ofBijective _ hbij).apply_symm_apply v
      simpa [hdu, hdv] using hspec
  · rintro ⟨p, hp3, e, q, hprism⟩
    exact isPrism_of_isShiftedPrism hprism (by simpa using hp3)

/-- Each relabeled and shifted odd prism with three or more columns passes `isOddPrism`. -/
theorem isOddPrism_of_isShiftedPrism {I : Type*} [Fintype I] [DecidableEq I]
    {e : V ≃ I × Bool} {q : V → ℚ} {c : V → V → ℚ}
    (h : IsShiftedPrism e q c) (hp : 3 ≤ Fintype.card I) (hodd : Odd (Fintype.card I)) :
    isOddPrism c = true := by
  unfold isOddPrism
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, isPrism_of_isShiftedPrism h hp⟩
  have hdiv : Fintype.card V / 2 = Fintype.card I := by
    rw [h.card_eq]
    omega
  rw [hdiv]
  rcases hodd with ⟨k, hk⟩
  omega

/-- The accepted family consists of the relabeled and shifted odd prisms with three or more columns. -/
theorem isOddPrism_eq_true_iff (c : V → V → ℚ) :
    isOddPrism c = true ↔
      ∃ p : ℕ, 3 ≤ p ∧ Odd p ∧ ∃ (e : V ≃ Fin p × Bool) (q : V → ℚ), IsShiftedPrism e q c := by
  unfold isOddPrism
  rw [Bool.and_eq_true, decide_eq_true_eq, isPrism_eq_true_iff]
  constructor
  · rintro ⟨hmod, p, hp3, e, q, hprism⟩
    have hp_eq : Fintype.card V / 2 = p := by
      have hc := hprism.card_eq
      simp only [Fintype.card_fin] at hc
      omega
    rw [hp_eq] at hmod
    exact ⟨p, hp3, Nat.odd_iff.mpr hmod, e, q, hprism⟩
  · rintro ⟨p, hp3, hodd, e, q, hprism⟩
    have hp_eq : Fintype.card V / 2 = p := by
      have hc := hprism.card_eq
      simp only [Fintype.card_fin] at hc
      omega
    exact ⟨by rw [hp_eq]; exact Nat.odd_iff.mp hodd, p, hp3, e, q, hprism⟩

end Recognition

section TableReadBounds

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The list contains one copy of each off-diagonal entry of `c`. -/
def readOffDiag (c : V → V → ℚ) : List ((V × V) × ℚ) :=
  (vertices V).flatMap fun u =>
    ((vertices V).filter fun v => decide (v ≠ u)).map fun v => ((u, v), c u v)

/-- Read the value stored for `(u, v)` in an off-diagonal entry list. -/
def tableLookup (t : List ((V × V) × ℚ)) (u v : V) : ℚ :=
  match t.find? (fun entry => decide (entry.1 = (u, v))) with
  | some entry => entry.2
  | none => 0

/-- The off-diagonal table read uses `n * (n - 1)` queries to `c`. -/
theorem readOffDiag_length (c : V → V → ℚ) :
    (readOffDiag c).length = Fintype.card V * (Fintype.card V - 1) := by
  unfold readOffDiag
  rw [List.length_flatMap]
  have hrow (u : V) :
      (((vertices V).filter fun v => decide (v ≠ u)).map fun v => ((u, v), c u v)).length =
        Fintype.card V - 1 := by
    rw [List.length_map]
    have hnd : ((vertices V).filter fun v => decide (v ≠ u)).Nodup :=
      vertices_nodup.filter _
    have hfin : ((vertices V).filter fun v => decide (v ≠ u)).toFinset =
        (univ : Finset V).erase u := by
      ext v
      simp [mem_vertices]
    have hcard := List.toFinset_card_of_nodup hnd
    rw [hfin, card_erase_of_mem (mem_univ u), card_univ] at hcard
    exact hcard.symm
  have hmap : ((vertices V).map fun u =>
      (((vertices V).filter fun v => decide (v ≠ u)).map fun v => ((u, v), c u v)).length) =
      (vertices V).map fun _ => Fintype.card V - 1 := by
    refine List.map_congr_left fun u _ => hrow u
  rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, vertices_length]

/-- The off-diagonal table read uses at most `n ^ 2` queries to `c`. -/
theorem readOffDiag_length_le (c : V → V → ℚ) :
    (readOffDiag c).length ≤ Fintype.card V ^ 2 := by
  rw [readOffDiag_length, pow_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- For off-diagonal entries, the table gives the exact cost `c u v`. -/
theorem tableLookup_readOffDiag (c : V → V → ℚ) {u v : V} (huv : u ≠ v) :
    tableLookup (readOffDiag c) u v = c u v := by
  unfold tableLookup
  have hmem : ((u, v), c u v) ∈ readOffDiag c := by
    unfold readOffDiag
    refine List.mem_flatMap.mpr ⟨u, mem_vertices u, ?_⟩
    refine List.mem_map.mpr ⟨v, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨mem_vertices v, decide_eq_true (Ne.symm huv)⟩
  cases hf : (readOffDiag c).find? (fun entry => decide (entry.1 = (u, v))) with
  | none =>
    have hnone := List.find?_eq_none.mp hf ((u, v), c u v) hmem
    simp at hnone
  | some entry =>
    have hpred : entry.1 = (u, v) := decide_eq_true_eq.mp (List.find?_some (p := fun entry : (V × V) × ℚ => decide (entry.1 = (u, v))) hf)
    have hem : entry ∈ readOffDiag c := List.mem_of_find?_eq_some hf
    unfold readOffDiag at hem
    obtain ⟨u', _, hu'⟩ := List.mem_flatMap.mp hem
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hu'
    simp only [Prod.mk.injEq] at hpred
    rcases hpred with ⟨rfl, rfl⟩
    rfl

theorem rowOff_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) (u : V) :
    rowOff c₁ u = rowOff c₂ u := by
  refine sum_congr rfl fun v hv => h u v (mem_erase.mp hv).1.symm

theorem score_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) {u v : V} (huv : u ≠ v) :
    score c₁ u v = score c₂ u v := by
  simp only [score, h u v huv, rowOff_congr_offDiag h]

theorem offDiagScores_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) :
    offDiagScores c₁ = offDiagScores c₂ := by
  unfold offDiagScores
  refine image_congr fun p hp => score_congr_offDiag h (mem_offDiag.mp hp).2.2

theorem isRecoveredPair_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) (u v : V) :
    isRecoveredPair c₁ u v = isRecoveredPair c₂ u v := by
  by_cases huv : u = v
  · subst huv; simp [isRecoveredPair]
  · simp [isRecoveredPair, minScore, offDiagScores_congr_offDiag h, score_congr_offDiag h huv]

theorem isSameLayer_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) (u v : V) :
    isSameLayer c₁ u v = isSameLayer c₂ u v := by
  by_cases huv : u = v
  · subst huv; simp [isSameLayer]
  · simp [isSameLayer, midScore, minScore, offDiagScores_congr_offDiag h,
      score_congr_offDiag h huv]

theorem orderedPairs_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) (a : V) :
    orderedPairs c₁ a = orderedPairs c₂ a := by
  have hpartner (u : V) : partner c₁ u = partner c₂ u := by
    simp only [partner, partner?]
    congr 2
    funext v
    exact isRecoveredPair_congr_offDiag h u v
  have hlayer : anchorLayer c₁ a = anchorLayer c₂ a := by
    simp only [anchorLayer]
    congr 2
    funext v
    exact isSameLayer_congr_offDiag h a v
  simp only [orderedPairs, hlayer]
  refine List.map_congr_left fun v _ => by rw [hpartner v]

theorem recoveredPotential_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) (u : V) :
    recoveredPotential c₁ u = recoveredPotential c₂ u := by
  simp only [recoveredPotential, rowOff_congr_offDiag h]

theorem isPrism_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) :
    isPrism c₁ = isPrism c₂ := by
  unfold isPrism
  dsimp only
  split_ifs with hsz
  · cases hv : vertices V with
    | nil => rfl
    | cons a rest =>
      have hps : orderedPairs c₁ a = orderedPairs c₂ a := orderedPairs_congr_offDiag h a
      simp only [hps]
      split_ifs with hlen
      · rw [decide_eq_decide]
        refine and_congr_right fun hnd => forall_congr' fun x => forall_congr' fun y =>
          imp_congr_right fun hxy => ?_
        have hne : decodePair (orderedPairs c₂ a) hlen x ≠
            decodePair (orderedPairs c₂ a) hlen y :=
          fun heq => hxy (decodePair_injective (orderedPairs c₂ a) hlen hnd heq)
        rw [h _ _ hne, recoveredPotential_congr_offDiag h, recoveredPotential_congr_offDiag h]
      · rfl
  · rfl

theorem isOddPrism_congr_offDiag {c₁ c₂ : V → V → ℚ}
    (h : ∀ u v : V, u ≠ v → c₁ u v = c₂ u v) :
    isOddPrism c₁ = isOddPrism c₂ := by
  simp [isOddPrism, isPrism_congr_offDiag h]

/-- Recovery and recognition use at most `n * (n - 1) ≤ n ^ 2` table reads of `c`.
Each recovered output gives the same value on `tableLookup (readOffDiag c)` and on `c`. -/
theorem recovery_table_reads_bound (c : V → V → ℚ) :
    (readOffDiag c).length = Fintype.card V * (Fintype.card V - 1) ∧
    (readOffDiag c).length ≤ Fintype.card V ^ 2 ∧
    (∀ u v : V, isRecoveredPair (tableLookup (readOffDiag c)) u v = isRecoveredPair c u v) ∧
    (∀ u v : V, isSameLayer (tableLookup (readOffDiag c)) u v = isSameLayer c u v) ∧
    (∀ a : V, orderedPairs (tableLookup (readOffDiag c)) a = orderedPairs c a) ∧
    (∀ u : V, recoveredPotential (tableLookup (readOffDiag c)) u = recoveredPotential c u) ∧
    isPrism (tableLookup (readOffDiag c)) = isPrism c ∧
    isOddPrism (tableLookup (readOffDiag c)) = isOddPrism c := by
  have hagree : ∀ u v : V, u ≠ v → tableLookup (readOffDiag c) u v = c u v :=
    fun _ _ huv => tableLookup_readOffDiag c huv
  exact ⟨readOffDiag_length c, readOffDiag_length_le c,
    fun u v => isRecoveredPair_congr_offDiag hagree u v,
    fun u v => isSameLayer_congr_offDiag hagree u v,
    fun a => orderedPairs_congr_offDiag hagree a,
    fun u => recoveredPotential_congr_offDiag hagree u,
    isPrism_congr_offDiag hagree,
    isOddPrism_congr_offDiag hagree⟩

end TableReadBounds

#print axioms baseCost_cast_eq
#print axioms baseCost_rowOff_sum
#print axioms rowOff_eq
#print axioms score_eq
#print axioms offDiagScores_eq
#print axioms minScore_eq
#print axioms midScore_eq
#print axioms isRecoveredPair_eq_true_iff
#print axioms isOffDiagSameLayer_eq_true_iff
#print axioms isSameLayer_eq_true_iff
#print axioms partner?_eq_some
#print axioms orderedPairs_isColumnOrder
#print axioms orderedPairs_orientation
#print axioms recoveredPotential_eq
#print axioms isPrism_eq_true_iff
#print axioms isOddPrism_eq_true_iff
#print axioms isOddPrism_of_isShiftedPrism
#print axioms recovery_table_reads_bound

end PrismRecovery
