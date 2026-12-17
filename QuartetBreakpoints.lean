import QuartetUniform

namespace TourDecomposition.Quartet
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The radius at which one strict quartet winner loses its margin. -/
def winnerRadius (q : V → V → ℚ) (a b c d : V) : ℚ :=
  (min (q a c + q b d) (q a d + q b c) - (q a b + q c d)) / 4

/-- The ordered distinct winners on one clean set. -/
def winnerData (q : V → V → ℚ) (S : Finset V) : Finset (((V × V) × V) × V) :=
  (((S.product S).product S).product S).filter fun z =>
    let a := z.1.1.1
    let b := z.1.1.2
    let c := z.1.2
    let d := z.2
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ Wins q a b c d

/-- The clean quartet breakpoints are nonnegative rational numbers. -/
def cleanBreakpoints (q : V → V → ℚ) (S : Finset V) : Finset ℚ :=
  (winnerData q S).image fun z => winnerRadius q z.1.1.1 z.1.1.2 z.1.2 z.2

/-- The global breakpoints use all vertices. -/
def quartetBreakpoints (q : V → V → ℚ) : Finset ℚ :=
  cleanBreakpoints q univ

/-- Keep the global breakpoints that are at most the supplied radius. -/
def breakpointsLE (q : V → V → ℚ) (ε : ℚ) : Finset ℚ :=
  (quartetBreakpoints q).filter fun ρ => ρ ≤ ε

omit [LinearOrder V] [Fintype V] in
theorem winsMargin_iff_lt_winnerRadius {q : V → V → ℚ} {ε : ℚ} {a b c d : V}
    : WinsMargin q ε a b c d ↔ ε < winnerRadius q a b c d := by
  let α := q a b + q c d
  let β := q a c + q b d
  let γ := q a d + q b c
  have hfour : (0 : ℚ) < 4 := by norm_num
  unfold WinsMargin winnerRadius
  change α + 4 * ε < β ∧ α + 4 * ε < γ ↔ ε < (min β γ - α) / 4
  rw [lt_div_iff₀ hfour]
  constructor
  · rintro ⟨hβ,hγ⟩
    have hm : α + 4 * ε < min β γ := lt_min hβ hγ
    linarith
  · intro h
    have hβ := min_le_left β γ
    have hγ := min_le_right β γ
    constructor <;> linarith

omit [LinearOrder V] [Fintype V] in
theorem winnerRadius_pos {q : V → V → ℚ} {a b c d : V}
    (hw : Wins q a b c d) : 0 < winnerRadius q a b c d := by
  apply winsMargin_iff_lt_winnerRadius.mp
  simpa [WinsMargin] using hw

omit [Fintype V] in
theorem mem_cleanBreakpoints {q : V → V → ℚ} {S : Finset V}
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hw : Wins q a b c d) :
    winnerRadius q a b c d ∈ cleanBreakpoints q S := by
  apply mem_image.mpr
  refine ⟨(((a,b),c),d),?_,rfl⟩
  simp [winnerData,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,hw]

omit [Fintype V] in
theorem cleanBreakpoints_nonneg (q : V → V → ℚ) (S : Finset V) {ρ : ℚ}
    (hρ : ρ ∈ cleanBreakpoints q S) : 0 ≤ ρ := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hρ
  have hd := (mem_filter.mp hz).2
  exact (winnerRadius_pos hd.2.2.2.2.2.2).le

omit [Fintype V] in
theorem cleanBreakpoints_card_le (q : V → V → ℚ) (S : Finset V) :
    (cleanBreakpoints q S).card ≤ S.card ^ 4 := by
  calc
    (cleanBreakpoints q S).card ≤ (winnerData q S).card := card_image_le
    _ ≤ ((((S.product S).product S).product S)).card := by
      unfold winnerData
      exact card_filter_le _ _
    _ = S.card ^ 4 := by simp; ring

theorem quartetBreakpoints_card_le (q : V → V → ℚ) :
    (quartetBreakpoints q).card ≤ Fintype.card V ^ 4 := by
  simpa [quartetBreakpoints] using cleanBreakpoints_card_le q (univ : Finset V)

theorem quartetBreakpoints_nonneg (q : V → V → ℚ) {ρ : ℚ}
    (hρ : ρ ∈ quartetBreakpoints q) : 0 ≤ ρ :=
  cleanBreakpoints_nonneg q univ hρ

theorem cleanBreakpoints_subset (q : V → V → ℚ) (S : Finset V) :
    cleanBreakpoints q S ⊆ quartetBreakpoints q := by
  intro ρ hρ
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hρ
  apply mem_image.mpr
  refine ⟨z,?_,rfl⟩
  have hd := (mem_filter.mp hz).2
  apply mem_filter.mpr
  refine ⟨?_,hd⟩
  simp

omit [Fintype V] in
theorem quartetMargin_iff_breakpoints {q : V → V → ℚ} {S : Finset V} {ε : ℚ} :
    QuartetMargin q S ε ↔ ∀ ρ ∈ cleanBreakpoints q S, ε < ρ := by
  constructor
  · intro hm ρ hρ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hρ
    unfold winnerData at hz
    have hz' := mem_filter.mp hz
    have hd := (mem_product.mp hz'.1).2
    have hzc := (mem_product.mp hz'.1).1
    have hc := (mem_product.mp hzc).2
    have hzab := (mem_product.mp hzc).1
    have hb := (mem_product.mp hzab).2
    have ha := (mem_product.mp hzab).1
    have hcond := hz'.2
    apply winsMargin_iff_lt_winnerRadius.mp
    exact hm _ ha _ hb _ hc _ hd hcond.1 hcond.2.1 hcond.2.2.1
      hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2
  · intro h a ha b hb c hc d hd hab hac had hbc hbd hcd hw
    apply winsMargin_iff_lt_winnerRadius.mpr
    exact h _ (mem_cleanBreakpoints ha hb hc hd hab hac had hbc hbd hcd hw)

omit [Fintype V] in
theorem quartetMargin_mono {q : V → V → ℚ} {S : Finset V} {ε ε' : ℚ}
    (hε : ε ≤ ε') (hm : QuartetMargin q S ε') : QuartetMargin q S ε := by
  rw [quartetMargin_iff_breakpoints] at hm ⊢
  intro ρ hρ
  exact lt_of_le_of_lt hε (hm ρ hρ)

theorem good_margin_eq_of_breakpointsLE_eq {q : V → V → ℚ} {S : Finset V}
    {ε ε' : ℚ} (_hε : 0 ≤ ε) (_hε' : 0 ≤ ε')
    (heq : breakpointsLE q ε = breakpointsLE q ε') :
    (Good q S ∧ QuartetMargin q S ε) ↔ (Good q S ∧ QuartetMargin q S ε') := by
  have hcmp : ∀ ρ ∈ cleanBreakpoints q S, ε < ρ ↔ ε' < ρ := by
    intro ρ hρ
    have hglobal := cleanBreakpoints_subset q S hρ
    constructor
    · intro hlt
      by_contra hnot
      have hle : ρ ≤ ε' := le_of_not_gt hnot
      have hm : ρ ∈ breakpointsLE q ε' := mem_filter.mpr ⟨hglobal,hle⟩
      rw [← heq] at hm
      exact (not_le_of_gt hlt) (mem_filter.mp hm).2
    · intro hlt
      by_contra hnot
      have hle : ρ ≤ ε := le_of_not_gt hnot
      have hm : ρ ∈ breakpointsLE q ε := mem_filter.mpr ⟨hglobal,hle⟩
      rw [heq] at hm
      exact (not_le_of_gt hlt) (mem_filter.mp hm).2
  rw [quartetMargin_iff_breakpoints,quartetMargin_iff_breakpoints]
  constructor <;> rintro ⟨hg,hm⟩ <;> refine ⟨hg,?_⟩
  · exact fun ρ hρ => (hcmp ρ hρ).mp (hm ρ hρ)
  · exact fun ρ hρ => (hcmp ρ hρ).mpr (hm ρ hρ)

theorem good_margin_constant_interval {q : V → V → ℚ} {S : Finset V}
    {ε ε' : ℚ} (hε : 0 ≤ ε) (hεε' : ε ≤ ε')
    (hnext : ∀ ρ ∈ quartetBreakpoints q, ε < ρ → ε' < ρ) :
    (Good q S ∧ QuartetMargin q S ε) ↔ (Good q S ∧ QuartetMargin q S ε') := by
  apply good_margin_eq_of_breakpointsLE_eq hε (hε.trans hεε')
  ext ρ
  simp only [breakpointsLE,mem_filter]
  constructor
  · rintro ⟨hρ,hle⟩
    exact ⟨hρ,hle.trans hεε'⟩
  · rintro ⟨hρ,hle⟩
    refine ⟨hρ,?_⟩
    by_contra hnot
    exact (not_lt_of_ge hle) (hnext ρ hρ (lt_of_not_ge hnot))

theorem good_margin_constant_before_next {q : V → V → ℚ} {S : Finset V}
    {ε ε' ρ : ℚ} (hε : 0 ≤ ε) (hεε' : ε ≤ ε')
    (_hρ : ρ ∈ quartetBreakpoints q) (_hερ : ε < ρ)
    (hleast : ∀ σ ∈ quartetBreakpoints q, ε < σ → ρ ≤ σ) (hε'ρ : ε' < ρ) :
    (Good q S ∧ QuartetMargin q S ε) ↔ (Good q S ∧ QuartetMargin q S ε') := by
  apply good_margin_constant_interval hε hεε'
  intro σ hσ hεσ
  exact lt_of_lt_of_le hε'ρ (hleast σ hσ hεσ)

omit [Fintype V] in
theorem quartetMargin_iff_lt_min {q : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (hne : (cleanBreakpoints q S).Nonempty) :
    QuartetMargin q S ε ↔ ε < (cleanBreakpoints q S).min' hne := by
  rw [quartetMargin_iff_breakpoints]
  constructor
  · intro h
    exact h _ (min'_mem _ _)
  · intro h ρ hρ
    exact h.trans_le (min'_le _ _ hρ)

omit [Fintype V] in
theorem good_margin_iff_lt_min {q : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (hne : (cleanBreakpoints q S).Nonempty) :
    (Good q S ∧ QuartetMargin q S ε) ↔
      (Good q S ∧ ε < (cleanBreakpoints q S).min' hne) := by
  rw [quartetMargin_iff_lt_min hne]

omit [Fintype V] in
theorem quartetMargin_of_no_breakpoints {q : V → V → ℚ} {S : Finset V} {ε : ℚ}
    (hempty : cleanBreakpoints q S = ∅) : QuartetMargin q S ε := by
  rw [quartetMargin_iff_breakpoints,hempty]
  simp

#print axioms quartetBreakpoints_card_le
#print axioms quartetMargin_iff_breakpoints
#print axioms good_margin_eq_of_breakpointsLE_eq
#print axioms good_margin_constant_before_next
#print axioms quartetMargin_iff_lt_min
#print axioms good_margin_iff_lt_min

end TourDecomposition.Quartet
