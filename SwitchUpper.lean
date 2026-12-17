import SwitchLower
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

namespace SwitchUpper

noncomputable section

/-- Shifted weight of a vertex pair for the anchor `r`. -/
def anchorWeight {V : Type*} (c : V → V → ℝ) (r i j : V) : ℝ :=
  c i j - c i r - c j r

/-- Finite set of vertices different from the anchor `r` and the vertex `i`. -/
def rowDomain {V : Type*} [Fintype V] [DecidableEq V] (r i : V) : Finset V :=
  (Finset.univ.erase r).erase i

/-- Midpoint of the range of `anchorWeight c r i` on `rowDomain r i`. -/
def rowMidpoint {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (r i : V) : ℝ :=
  if h : (rowDomain r i).Nonempty then
    ((rowDomain r i).sup' h (anchorWeight c r i) +
      (rowDomain r i).inf' h (anchorWeight c r i)) / 2
  else 0

/-- Vertex potential from the anchor `r` and the reference vertex `s`. -/
def anchorPotential {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (r s i : V) : ℝ :=
  if i = r then -(rowMidpoint c r s) / 2
  else c i r + rowMidpoint c r i / 2

private lemma mem_rowDomain {V : Type*} [Fintype V] [DecidableEq V] {r i j : V} :
    j ∈ rowDomain r i ↔ j ≠ i ∧ j ≠ r := by
  simp [rowDomain]

/-- The shifted weight `anchorWeight` is symmetrical if `c` is symmetrical. -/
theorem anchorWeight_symm {V : Type*} (c : V → V → ℝ)
    (hc_symm : ∀ i j : V, c i j = c j i) (r i j : V) :
    anchorWeight c r i j = anchorWeight c r j i := by
  dsimp [anchorWeight]
  rw [hc_symm i j]
  ring

/-- The difference of two values in row `i` equals a four-vertex switch with `r`. -/
theorem anchorWeight_sub_eq_switchVal {V : Type*} (c : V → V → ℝ) (r i j k : V) :
    anchorWeight c r i j - anchorWeight c r i k = SwitchLower.switchVal c i j k r := by
  dsimp [anchorWeight, SwitchLower.switchVal]
  ring

/-- The absolute difference of two values in row `i` is less than or equal to `H`. -/
theorem abs_anchorWeight_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hswitch : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {r i j k : V} (hir : i ≠ r) (hj : j ∈ rowDomain r i) (hk : k ∈ rowDomain r i) :
    |anchorWeight c r i j - anchorWeight c r i k| ≤ H := by
  by_cases hjk : j = k
  · subst hjk
    simpa using hH
  · obtain ⟨hji, hjr⟩ := mem_rowDomain.mp hj
    obtain ⟨hki, hkr⟩ := mem_rowDomain.mp hk
    have hdist : SwitchLower.PairwiseDistinct4 i j k r :=
      ⟨Ne.symm hji, Ne.symm hki, hir, hjk, hjr, hkr⟩
    rw [anchorWeight_sub_eq_switchVal]
    exact hswitch i j k r hdist

/-- Each value in row `i` has distance less than or equal to `H / 2` from `rowMidpoint c r i`. -/
theorem abs_anchorWeight_sub_rowMidpoint_le {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hswitch : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {r i j : V} (hir : i ≠ r) (hj : j ∈ rowDomain r i) :
    |anchorWeight c r i j - rowMidpoint c r i| ≤ H / 2 := by
  have hne : (rowDomain r i).Nonempty := ⟨j, hj⟩
  have hsup_le : ∀ k ∈ rowDomain r i,
      (rowDomain r i).sup' hne (anchorWeight c r i) - H ≤ anchorWeight c r i k := by
    intro k hk
    suffices (rowDomain r i).sup' hne (anchorWeight c r i) ≤ anchorWeight c r i k + H by
      linarith
    refine Finset.sup'_le hne (anchorWeight c r i) fun a ha => ?_
    have hab := (abs_le.mp (abs_anchorWeight_sub_le c H hH hswitch hir ha hk)).2
    linarith
  have hrange :
      (rowDomain r i).sup' hne (anchorWeight c r i) - H ≤
        (rowDomain r i).inf' hne (anchorWeight c r i) :=
    Finset.le_inf' hne (anchorWeight c r i) hsup_le
  have hlo : (rowDomain r i).inf' hne (anchorWeight c r i) ≤ anchorWeight c r i j :=
    Finset.inf'_le (anchorWeight c r i) hj
  have hhi : anchorWeight c r i j ≤ (rowDomain r i).sup' hne (anchorWeight c r i) :=
    Finset.le_sup' (anchorWeight c r i) hj
  rw [rowMidpoint, dif_pos hne, abs_le]
  constructor <;> linarith

/-- The distance between two non-anchor row midpoints is at most `H`. -/
theorem abs_rowMidpoint_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (H : ℝ)
    (hc_symm : ∀ i j : V, c i j = c j i)
    (hH : 0 ≤ H)
    (hswitch : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {r i j : V} (hir : i ≠ r) (hjr : j ≠ r) :
    |rowMidpoint c r i - rowMidpoint c r j| ≤ H := by
  by_cases hij : i = j
  · subst hij
    simpa using hH
  · have hj : j ∈ rowDomain r i := mem_rowDomain.mpr ⟨Ne.symm hij, hjr⟩
    have hi : i ∈ rowDomain r j := mem_rowDomain.mpr ⟨hij, hir⟩
    have h1 := abs_le.mp (abs_anchorWeight_sub_rowMidpoint_le c H hH hswitch hir hj)
    have h2 := abs_le.mp (abs_anchorWeight_sub_rowMidpoint_le c H hH hswitch hjr hi)
    have hsym := anchorWeight_symm c hc_symm r i j
    rw [abs_le]
    constructor <;> linarith

/-- For each anchor `r` and vertex `s ≠ r`, `anchorPotential` has off-diagonal error less than or
equal to `H / 2`. -/
theorem anchorPotential_bound {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (H : ℝ)
    (hc_symm : ∀ i j : V, c i j = c j i)
    (hH : 0 ≤ H)
    (hswitch : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H)
    {r s : V} (hsr : s ≠ r) {i j : V} (hij : i ≠ j) :
    |c i j - anchorPotential c r s i - anchorPotential c r s j| ≤ H / 2 := by
  by_cases hir : i = r
  · subst hir
    have hjr : j ≠ i := Ne.symm hij
    have hmid := abs_le.mp (abs_rowMidpoint_sub_le c H hc_symm hH hswitch hsr hjr)
    have hsym : c i j = c j i := hc_symm i j
    simp only [anchorPotential, ↓reduceIte, hjr]
    rw [abs_le]
    constructor <;> linarith
  · by_cases hjr : j = r
    · subst hjr
      have hmid := abs_le.mp (abs_rowMidpoint_sub_le c H hc_symm hH hswitch hsr hir)
      simp only [anchorPotential, hir, ↓reduceIte]
      rw [abs_le]
      constructor <;> linarith
    · have hj : j ∈ rowDomain r i := mem_rowDomain.mpr ⟨Ne.symm hij, hjr⟩
      have hi : i ∈ rowDomain r j := mem_rowDomain.mpr ⟨hij, hir⟩
      have h1 := abs_le.mp (abs_anchorWeight_sub_rowMidpoint_le c H hH hswitch hir hj)
      have h2 := abs_le.mp (abs_anchorWeight_sub_rowMidpoint_le c H hH hswitch hjr hi)
      have hsym := anchorWeight_symm c hc_symm r i j
      simp only [anchorPotential, hir, hjr, ↓reduceIte]
      dsimp [anchorWeight] at h1 h2 hsym
      rw [abs_le]
      constructor <;> linarith

/-- A symmetric cost table on at most two vertices has an exact off-diagonal vertex potential. -/
theorem exists_potential_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (hc_symm : ∀ i j : V, c i j = c j i)
    (hcard : Fintype.card V ≤ 2) :
    ∃ p : V → ℝ, ∀ i j : V, i ≠ j → c i j - p i - p j = 0 := by
  by_cases h1 : Fintype.card V ≤ 1
  · refine ⟨fun _ => 0, fun i j hij => ?_⟩
    exact False.elim (hij (Fintype.card_le_one_iff.mp h1 i j))
  · have h2 : Fintype.card V = 2 := by omega
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨r⟩ := Fintype.card_pos_iff.mp hpos
    have herase_card : (Finset.univ.erase r).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, h2]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase r).card)
    have har : a ≠ r := (Finset.mem_erase.mp ha).1
    have hmem : ∀ v : V, v = r ∨ v = a := by
      intro v
      by_cases hvr : v = r
      · exact Or.inl hvr
      · right
        have hv : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩
        exact Finset.card_le_one.mp (by omega : (Finset.univ.erase r).card ≤ 1) v hv a ha
    refine ⟨fun v => if v = r then 0 else c r a, fun i j hij => ?_⟩
    rcases hmem i with hi | hi <;> rcases hmem j with hj | hj
    · exact False.elim (hij (hi.trans hj.symm))
    · rw [hi, hj]
      simp [har]
    · rw [hi, hj, hc_symm a r]
      simp [har]
    · exact False.elim (hij (hi.trans hj.symm))

/-- If all absolute switch values are at most `H`, a potential gives error at most `H / 2` on all distinct pairs. -/
theorem exists_potential_of_switch_le {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (H : ℝ)
    (hc_symm : ∀ i j : V, c i j = c j i)
    (hH : 0 ≤ H)
    (hswitch : ∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
      |SwitchLower.switchVal c u v x y| ≤ H) :
    ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ H / 2 := by
  by_cases hcard : Fintype.card V ≤ 2
  · obtain ⟨p, hp⟩ := exists_potential_of_card_le_two c hc_symm hcard
    refine ⟨p, fun i j hij => ?_⟩
    rw [hp i j hij, abs_zero]
    linarith
  · have h3 : 3 ≤ Fintype.card V := by omega
    obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have herase_pos : 0 < (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp herase_pos
    have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
    exact ⟨anchorPotential c r s, fun i j hij =>
      anchorPotential_bound c H hc_symm hH hswitch hsr hij⟩

/-- For `α < 1 / 2`, a finite table has maximum switch imbalance `1`. No potential gives error at most `α`. -/
theorem exists_lower_witness_of_lt_half {α : ℝ} (hα : α < (1 : ℝ) / 2) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∀ u v : SwitchLower.V k, SwitchLower.halfCost k u v = SwitchLower.halfCost k v u) ∧
      (∀ u v x y : SwitchLower.V k, SwitchLower.PairwiseDistinct4 u v x y →
        |SwitchLower.switchVal (SwitchLower.halfCost k) u v x y| ≤ 1) ∧
      (∃ u v x y : SwitchLower.V k, SwitchLower.PairwiseDistinct4 u v x y ∧
        |SwitchLower.switchVal (SwitchLower.halfCost k) u v x y| = 1) ∧
      ¬ ∃ p : SwitchLower.V k → ℝ, ∀ u v : SwitchLower.V k, u ≠ v →
        |SwitchLower.halfCost k u v - p u - p v| ≤ α := by
  let δ : ℝ := 2 - 4 * α
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  obtain ⟨k, hk, hgap⟩ := SwitchLower.gap_approaches_two hδ
  have hα_lt : α < ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
    have hrew : (2 - δ) * ((1 : ℝ) / 4) = α := by
      dsimp [δ]
      ring
    linarith
  refine ⟨k, hk, SwitchLower.halfCost_symm k,
    fun u v x y _ => SwitchLower.halfCost_switch_le_one k u v x y,
    SwitchLower.halfCost_exists_switch_eq_one hk, ?_⟩
  rintro ⟨p, hp⟩
  have hlow := SwitchLower.halfCost_potential_lower hk p α hp
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2kpos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have h2k_ne : 2 * (k : ℝ) ≠ 0 := ne_of_gt h2kpos
  have hmul : (2 * (k : ℝ)) * α < (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) :=
    mul_lt_mul_of_pos_left hα_lt h2kpos
  have hcancel : (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) = (k : ℝ) - 1 := by
    field_simp [h2k_ne]
  linarith

/-- For `α < 1 / 2`, some `Fin n` has a symmetric table with maximum switch imbalance `1`. No potential gives error at most `α`. -/
theorem exists_fin_counterexample_of_lt_half {α : ℝ} (hα : α < (1 : ℝ) / 2) :
    ∃ (n : ℕ) (c : Fin n → Fin n → ℝ),
      (∀ i j : Fin n, c i j = c j i) ∧
      (∀ u v x y : Fin n, SwitchLower.PairwiseDistinct4 u v x y →
        |SwitchLower.switchVal c u v x y| ≤ 1) ∧
      (∃ u v x y : Fin n, SwitchLower.PairwiseDistinct4 u v x y ∧
        |SwitchLower.switchVal c u v x y| = 1) ∧
      ¬ ∃ p : Fin n → ℝ, ∀ i j : Fin n, i ≠ j → |c i j - p i - p j| ≤ α := by
  obtain ⟨k, _, hsymm, hle, heq, hnot⟩ := exists_lower_witness_of_lt_half hα
  let e : SwitchLower.V k ≃ Fin (Fintype.card (SwitchLower.V k)) :=
    Fintype.equivFin (SwitchLower.V k)
  let c : Fin (Fintype.card (SwitchLower.V k)) → Fin (Fintype.card (SwitchLower.V k)) → ℝ :=
    fun i j => SwitchLower.halfCost k (e.symm i) (e.symm j)
  refine ⟨Fintype.card (SwitchLower.V k), c, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact hsymm (e.symm i) (e.symm j)
  · intro u v x y hdist
    rcases hdist with ⟨huv, hux, huy, hvx, hvy, hxy⟩
    have hdist' : SwitchLower.PairwiseDistinct4 (e.symm u) (e.symm v) (e.symm x) (e.symm y) :=
      ⟨e.symm.injective.ne huv, e.symm.injective.ne hux, e.symm.injective.ne huy,
       e.symm.injective.ne hvx, e.symm.injective.ne hvy, e.symm.injective.ne hxy⟩
    exact hle (e.symm u) (e.symm v) (e.symm x) (e.symm y) hdist'
  · rcases heq with ⟨u, v, x, y, ⟨huv, hux, huy, hvx, hvy, hxy⟩, hval⟩
    refine ⟨e u, e v, e x, e y,
      ⟨e.injective.ne huv, e.injective.ne hux, e.injective.ne huy,
       e.injective.ne hvx, e.injective.ne hvy, e.injective.ne hxy⟩, ?_⟩
    simpa [c, SwitchLower.switchVal] using hval
  · rintro ⟨p, hp⟩
    apply hnot
    refine ⟨fun u => p (e u), fun u v huv => ?_⟩
    have h := hp (e u) (e v) (e.injective.ne huv)
    simpa [c] using h

/-- No factor below `1 / 2` suffices for all finite vertex sets with a positive maximum switch value. -/
theorem factor_half_not_improvable {α : ℝ} (hα : α < (1 : ℝ) / 2) :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (c : V → V → ℝ) (H : ℝ),
      (∀ i j : V, c i j = c j i) →
      0 < H →
      (∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
        |SwitchLower.switchVal c u v x y| ≤ H) →
      (∃ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y ∧
        |SwitchLower.switchVal c u v x y| = H) →
      ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ α * H) := by
  intro huniv
  obtain ⟨k, _, hsymm, hle, heq, hnot⟩ := exists_lower_witness_of_lt_half hα
  obtain ⟨p, hp⟩ := huniv (SwitchLower.V k) (SwitchLower.halfCost k) 1 hsymm zero_lt_one hle heq
  apply hnot
  refine ⟨p, fun u v huv => ?_⟩
  simpa using hp u v huv

/-- The potential bound holds for all finite decidable types if and only if `1 / 2 ≤ α`. -/
theorem uniform_factor_iff_half_le (α : ℝ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (c : V → V → ℝ) (H : ℝ),
      (∀ i j : V, c i j = c j i) →
      0 ≤ H →
      (∀ u v x y : V, SwitchLower.PairwiseDistinct4 u v x y →
        |SwitchLower.switchVal c u v x y| ≤ H) →
      ∃ p : V → ℝ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ α * H) ↔
    (1 : ℝ) / 2 ≤ α := by
  constructor
  · intro huniv
    by_contra hlt
    push_neg at hlt
    exact factor_half_not_improvable hlt (fun V _ _ c H hsymm hH hle _ =>
      huniv V c H hsymm (le_of_lt hH) hle)
  · intro hα V _ _ c H hsymm hH hswitch
    obtain ⟨p, hp⟩ := exists_potential_of_switch_le c H hsymm hH hswitch
    refine ⟨p, fun i j hij => ?_⟩
    have hbound : H / 2 ≤ α * H := by
      have h := mul_le_mul_of_nonneg_right hα hH
      linarith
    exact le_trans (hp i j hij) hbound

/-- The potential bound holds on all `Fin n` if and only if `1 / 2 ≤ α`. -/
theorem uniform_factor_fin_iff_half_le (α : ℝ) :
    (∀ (n : ℕ) (c : Fin n → Fin n → ℝ) (H : ℝ),
      (∀ i j : Fin n, c i j = c j i) →
      0 ≤ H →
      (∀ u v x y : Fin n, SwitchLower.PairwiseDistinct4 u v x y →
        |SwitchLower.switchVal c u v x y| ≤ H) →
      ∃ p : Fin n → ℝ, ∀ i j : Fin n, i ≠ j → |c i j - p i - p j| ≤ α * H) ↔
    (1 : ℝ) / 2 ≤ α := by
  constructor
  · intro huniv
    by_contra hlt
    push_neg at hlt
    obtain ⟨n, c, hsymm, hle, _, hnot⟩ := exists_fin_counterexample_of_lt_half hlt
    obtain ⟨p, hp⟩ := huniv n c 1 hsymm zero_le_one hle
    apply hnot
    refine ⟨p, fun i j hij => ?_⟩
    simpa using hp i j hij
  · intro hα n c H hsymm hH hswitch
    obtain ⟨p, hp⟩ := exists_potential_of_switch_le c H hsymm hH hswitch
    refine ⟨p, fun i j hij => ?_⟩
    have hbound : H / 2 ≤ α * H := by
      have h := mul_le_mul_of_nonneg_right hα hH
      linarith
    exact le_trans (hp i j hij) hbound

end

end SwitchUpper

#print axioms SwitchUpper.anchorWeight_symm
#print axioms SwitchUpper.anchorWeight_sub_eq_switchVal
#print axioms SwitchUpper.abs_anchorWeight_sub_le
#print axioms SwitchUpper.abs_anchorWeight_sub_rowMidpoint_le
#print axioms SwitchUpper.abs_rowMidpoint_sub_le
#print axioms SwitchUpper.anchorPotential_bound
#print axioms SwitchUpper.exists_potential_of_card_le_two
#print axioms SwitchUpper.exists_potential_of_switch_le
#print axioms SwitchUpper.exists_lower_witness_of_lt_half
#print axioms SwitchUpper.exists_fin_counterexample_of_lt_half
#print axioms SwitchUpper.factor_half_not_improvable
#print axioms SwitchUpper.uniform_factor_iff_half_le
#print axioms SwitchUpper.uniform_factor_fin_iff_half_le
