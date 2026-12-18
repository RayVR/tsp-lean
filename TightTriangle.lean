import TourGauge

/-!
# Tight triangle reduction

Each metric has a gauge-equivalent pseudometric with one tight triangle at
each vertex. This reduction preserves a four-thirds tour bound.
-/

namespace FractionalCuts

open Finset CutObjectives TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The ordered pairs of distinct vertices which avoid `v`. -/
def triangleWitnesses (v : V) : Finset (V × V) :=
  ((univ.erase v).product (univ.erase v)).filter fun e ↦ e.1 ≠ e.2

theorem triangleWitnesses_nonempty (hn : 3 ≤ Fintype.card V) (v : V) :
    (triangleWitnesses v).Nonempty := by
  have hcard : 1 < (univ.erase v : Finset V).card := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
    omega
  have hne : (univ.erase v : Finset V).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he] at hcard
    simp at hcard
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hba⟩ := exists_mem_ne hcard a
  refine ⟨(a, b), ?_⟩
  simp only [triangleWitnesses, mem_filter]
  exact ⟨mem_product.mpr ⟨ha, hb⟩, hba.symm⟩

/-- Half of the triangle slack at a vertex. -/
def triangleSlack (c : V → V → ℝ) (v : V) (e : V × V) : ℝ :=
  (c v e.1 + c v e.2 - c e.1 e.2) / 2

/-- Half the minimum triangle slack at `v`. -/
def tightTrianglePotential (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ) (v : V) : ℝ :=
  ((triangleWitnesses v).image (triangleSlack c v)).min'
    ((triangleWitnesses_nonempty hn v).image _)

theorem tightTrianglePotential_le (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ) {v a b : V}
    (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) :
    tightTrianglePotential hn c v ≤ (c v a + c v b - c a b) / 2 := by
  apply min'_le
  apply mem_image.mpr
  refine ⟨(a, b), ?_, rfl⟩
  simp [triangleWitnesses, triangleSlack, hav, hbv, hab]

theorem exists_tightTrianglePotential (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ) (v : V) :
    ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
      tightTrianglePotential hn c v = (c v a + c v b - c a b) / 2 := by
  have hm := min'_mem ((triangleWitnesses v).image (triangleSlack c v))
    ((triangleWitnesses_nonempty hn v).image _)
  obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_image.mp hm
  have hp := mem_filter.mp hab
  have he := mem_product.mp hp.1
  refine ⟨a, b, ?_, ?_, hp.2, ?_⟩
  · exact ne_of_mem_erase he.1
  · exact ne_of_mem_erase he.2
  · exact heq.symm

theorem tightTrianglePotential_nonneg (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ)
    (hs : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d) (v : V) :
    0 ≤ tightTrianglePotential hn c v := by
  obtain ⟨a, b, _, _, _, hp⟩ := exists_tightTrianglePotential hn c v
  rw [hp]
  have htri := ht a v b
  rw [hs a v] at htri
  linarith

/-- Subtract the tight-triangle potential from each off-diagonal edge. -/
def tightTriangleCost (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ) (a b : V) : ℝ :=
  if a = b then 0 else
    c a b - tightTrianglePotential hn c a - tightTrianglePotential hn c b

theorem tightTriangleCost_offdiag (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ) {a b : V} (hab : a ≠ b) :
    tightTriangleCost hn c a b =
      c a b - tightTrianglePotential hn c a - tightTrianglePotential hn c b := by
  simp [tightTriangleCost, hab]

private theorem exists_ne_pair (hn : 3 ≤ Fintype.card V)
    {a b : V} (hab : a ≠ b) : ∃ z, z ≠ a ∧ z ≠ b := by
  have hpos : 0 < (univ \ ({a, b} : Finset V)).card := by
    rw [card_sdiff (subset_univ _), card_univ, card_pair hab]
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  have hz' := mem_sdiff.mp hz
  simp only [mem_insert, mem_singleton, not_or] at hz'
  exact ⟨z, hz'.2.1, hz'.2.2⟩

/-- Tight-triangle normalization is a pseudometric with a tight triangle at each vertex. -/
theorem tight_triangle_reduction (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ)
    (hs : ∀ a b, c a b = c b a) :
    let c' := tightTriangleCost hn c
    (∀ a b, c' a b = c' b a) ∧
      (∀ a, c' a a = 0) ∧
      (∀ a b, 0 ≤ c' a b) ∧
      (∀ a b d, c' a d ≤ c' a b + c' b d) ∧
      ∀ v, ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
        c' v a + c' v b = c' a b := by
  dsimp only
  have hsymm : ∀ a b, tightTriangleCost hn c a b = tightTriangleCost hn c b a := by
    intro a b
    by_cases hab : a = b
    · subst b
      rfl
    rw [tightTriangleCost_offdiag hn c hab,
      tightTriangleCost_offdiag hn c (Ne.symm hab), hs b a]
    ring
  have hdiag : ∀ a, tightTriangleCost hn c a a = 0 := by
    intro a
    simp [tightTriangleCost]
  have hnonneg : ∀ a b, 0 ≤ tightTriangleCost hn c a b := by
    intro a b
    by_cases hab : a = b
    · subst b
      rw [hdiag]
    obtain ⟨z, hza, hzb⟩ := exists_ne_pair hn hab
    have ha := tightTrianglePotential_le hn c (Ne.symm hab) hza (Ne.symm hzb)
    have hb := tightTrianglePotential_le hn c hab hzb (Ne.symm hza)
    rw [tightTriangleCost_offdiag hn c hab]
    rw [hs b a] at hb
    linarith
  have htri : ∀ a b d,
      tightTriangleCost hn c a d ≤
        tightTriangleCost hn c a b + tightTriangleCost hn c b d := by
    intro a b d
    by_cases had : a = d
    · subst d
      rw [hdiag]
      exact add_nonneg (hnonneg a b) (hnonneg b a)
    by_cases hab : a = b
    · subst b
      rw [hdiag, zero_add]
    by_cases hbd : b = d
    · subst d
      rw [hdiag, add_zero]
    have hp := tightTrianglePotential_le hn c hab (Ne.symm hbd) had
    rw [hs b a] at hp
    rw [tightTriangleCost_offdiag hn c had,
      tightTriangleCost_offdiag hn c hab,
      tightTriangleCost_offdiag hn c hbd]
    linarith
  refine ⟨hsymm, hdiag, hnonneg, htri, ?_⟩
  intro v
  obtain ⟨a, b, hav, hbv, hab, hp⟩ := exists_tightTrianglePotential hn c v
  refine ⟨a, b, hav, hbv, hab, ?_⟩
  rw [tightTriangleCost_offdiag hn c hav.symm,
    tightTriangleCost_offdiag hn c hbv.symm,
    tightTriangleCost_offdiag hn c hab]
  linarith

/-- The normalization subtracts the same potential from each feasible objective. -/
theorem tight_triangle_objective (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ)
    {x : V → V → ℝ} (hx : SubtourFeasible x) :
    objective c x = objective (tightTriangleCost hn c) x +
      2 * ∑ v, tightTrianglePotential hn c v := by
  have heq : objective c x = objective (fun a b ↦
      tightTriangleCost hn c a b +
        (tightTrianglePotential hn c a + tightTrianglePotential hn c b)) x := by
    unfold objective
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hab : a = b
    · subst b
      simp [hx.diag_zero]
    · change c a b * x a b =
        (tightTriangleCost hn c a b +
          (tightTrianglePotential hn c a + tightTrianglePotential hn c b)) * x a b
      rw [tightTriangleCost_offdiag hn c hab]
      ring
  rw [heq, objective_add, objective_potential hx.symm hx.row_sum]

/-- A four-thirds bound for the normalized cost gives the same bound for the initial metric. -/
theorem tight_triangle_transfer (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℝ)
    (hs : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    {r : V} {l : List V} (hl : IsTour r l)
    (hb : pathCost (tightTriangleCost hn c) r l r ≤
      (4 / 3 : ℝ) * objective (tightTriangleCost hn c) x) :
    pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  have hcard : 2 ≤ Fintype.card V := hn.trans' (by omega)
  have hp := TourGauge.tour hcard (tightTriangleCost hn c) c
    (tightTrianglePotential hn c) 1 (fun a b hab ↦ by
      rw [tightTriangleCost_offdiag hn c hab]
      ring) hl
  have ho := tight_triangle_objective hn c hx
  have hsum : 0 ≤ ∑ v, tightTrianglePotential hn c v :=
    sum_nonneg fun v _ ↦ tightTrianglePotential_nonneg hn c hs ht v
  norm_num at hp ⊢
  linarith

/-- The four-thirds bound for tight triangular pseudometrics suffices. -/
theorem four_thirds_iff_tight_triangle (hn : 3 ≤ Fintype.card V)
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x) :
    (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      (∀ a, c a a = 0) →
      (∀ a b d, c a d ≤ c a b + c b d) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) ↔
    (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      (∀ a, c a a = 0) →
      (∀ a b d, c a d ≤ c a b + c b d) →
      (∀ v, ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
        c v a + c v b = c a b) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) := by
  constructor
  · intro h c hs hc ht _
    exact h c hs hc ht
  · intro h c hs _ ht
    obtain ⟨hs', hc', _, ht', hw'⟩ := tight_triangle_reduction hn c hs
    obtain ⟨l, hl, hb⟩ := h (tightTriangleCost hn c) hs' hc' ht' hw'
    exact ⟨l, hl, tight_triangle_transfer hn c hs ht hx hl hb⟩

#print axioms tight_triangle_reduction
#print axioms tight_triangle_objective
#print axioms tight_triangle_transfer
#print axioms four_thirds_iff_tight_triangle

end

end FractionalCuts
