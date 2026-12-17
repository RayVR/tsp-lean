import DirectedBase
import BalancedProtection

/-!
# Integer Rounding for Balanced Points

The construction gives a finite Eulerian multigraph from a balanced point.
-/

namespace DirectedGap

open Finset

noncomputable section

private def rounded {V : Type} (D : ℕ) (x : V → V → ℝ) (u v : V) : ℕ :=
  ⌈(D : ℝ) * x u v⌉₊

private def level {V : Type} [Fintype V] (D : ℕ) (x : V → V → ℝ) (u : V) : ℕ :=
  ⌈(D : ℝ) * ∑ v, x u v⌉₊ + Fintype.card V

private def rowDef {V : Type} [Fintype V]
    (D : ℕ) (x : V → V → ℝ) (u : V) : ℕ :=
  level D x u - ∑ v, rounded D x u v

private def colDef {V : Type} [Fintype V]
    (D : ℕ) (x : V → V → ℝ) (u : V) : ℕ :=
  level D x u - ∑ v, rounded D x v u

private def completed {V : Type} [Fintype V] [DecidableEq V]
    (root : V) (D : ℕ) (x : V → V → ℝ) (u v : V) : ℕ :=
  rounded D x u v + (if v = root then rowDef D x u else 0) +
    if u = root then colDef D x v else 0

private theorem rounded_lower {V : Type} (D : ℕ) (x : V → V → ℝ) (u v : V) :
    (D : ℝ) * x u v ≤ rounded D x u v :=
  Nat.le_ceil _

private theorem rounded_lt {V : Type} (D : ℕ) (x : V → V → ℝ)
    (hx : ∀ u v, 0 ≤ x u v) (u v : V) :
    (rounded D x u v : ℝ) < (D : ℝ) * x u v + 1 := by
  exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hx u v))

private theorem row_round_lower {V : Type} [Fintype V]
    (D : ℕ) (x : V → V → ℝ) (u : V) :
    (D : ℝ) * ∑ v, x u v ≤ (∑ v, rounded D x u v : ℕ) := by
  rw [mul_sum]
  push_cast
  exact sum_le_sum fun v _ ↦ rounded_lower D x u v

private theorem col_round_lower {V : Type} [Fintype V]
    (D : ℕ) (x : V → V → ℝ) (u : V) :
    (D : ℝ) * ∑ v, x v u ≤ (∑ v, rounded D x v u : ℕ) := by
  rw [mul_sum]
  push_cast
  exact sum_le_sum fun v _ ↦ rounded_lower D x v u

private theorem row_le_level {V : Type} [Fintype V] [Nonempty V]
    (D : ℕ) (x : V → V → ℝ) (hx : ∀ u v, 0 ≤ x u v) (u : V) :
    (∑ v, rounded D x u v) ≤ level D x u := by
  have hlt : ((∑ v, rounded D x u v : ℕ) : ℝ) <
      (D : ℝ) * ∑ v, x u v + Fintype.card V := by
    rw [Nat.cast_sum]
    calc
      ∑ v, (rounded D x u v : ℝ) < ∑ v, ((D : ℝ) * x u v + 1) :=
        sum_lt_sum_of_nonempty univ_nonempty fun v _ ↦ rounded_lt D x hx u v
      _ = (D : ℝ) * ∑ v, x u v + Fintype.card V := by
        rw [sum_add_distrib, ← mul_sum]
        simp
  have hceil := Nat.le_ceil ((D : ℝ) * ∑ v, x u v)
  have hcast : ((∑ v, rounded D x u v : ℕ) : ℝ) ≤ (level D x u : ℝ) := by
    calc
      ((∑ v, rounded D x u v : ℕ) : ℝ) ≤
          (D : ℝ) * ∑ v, x u v + Fintype.card V := le_of_lt hlt
      _ ≤ (⌈(D : ℝ) * ∑ v, x u v⌉₊ : ℝ) + Fintype.card V :=
        add_le_add_right hceil _
      _ = (level D x u : ℝ) := by simp [level]
  exact_mod_cast hcast

private theorem col_le_level {V : Type} [Fintype V] [Nonempty V]
    (D : ℕ) (x : V → V → ℝ) (hx : ∀ u v, 0 ≤ x u v)
    (hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u) (u : V) :
    (∑ v, rounded D x v u) ≤ level D x u := by
  have hlt : ((∑ v, rounded D x v u : ℕ) : ℝ) <
      (D : ℝ) * ∑ v, x v u + Fintype.card V := by
    rw [Nat.cast_sum]
    calc
      ∑ v, (rounded D x v u : ℝ) < ∑ v, ((D : ℝ) * x v u + 1) :=
        sum_lt_sum_of_nonempty univ_nonempty fun v _ ↦ rounded_lt D x hx v u
      _ = (D : ℝ) * ∑ v, x v u + Fintype.card V := by
        rw [sum_add_distrib, ← mul_sum]
        simp
  have hceil := Nat.le_ceil ((D : ℝ) * ∑ v, x u v)
  have hcast : ((∑ v, rounded D x v u : ℕ) : ℝ) ≤ (level D x u : ℝ) := by
    calc
      ((∑ v, rounded D x v u : ℕ) : ℝ) ≤
          (D : ℝ) * ∑ v, x v u + Fintype.card V := le_of_lt hlt
      _ = (D : ℝ) * ∑ v, x u v + Fintype.card V := by rw [hbal u]
      _ ≤ (⌈(D : ℝ) * ∑ v, x u v⌉₊ : ℝ) + Fintype.card V :=
        add_le_add_right hceil _
      _ = (level D x u : ℝ) := by simp [level]
  exact_mod_cast hcast

private theorem rowDef_le_card {V : Type} [Fintype V] [Nonempty V]
    (D : ℕ) (x : V → V → ℝ) (u : V) :
    rowDef D x u ≤ Fintype.card V := by
  have hceil : ⌈(D : ℝ) * ∑ v, x u v⌉₊ ≤ ∑ v, rounded D x u v :=
    Nat.ceil_le.mpr (row_round_lower D x u)
  unfold rowDef level
  omega

private theorem colDef_le_card {V : Type} [Fintype V] [Nonempty V]
    (D : ℕ) (x : V → V → ℝ)
    (hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u) (u : V) :
    colDef D x u ≤ Fintype.card V := by
  have hceil : ⌈(D : ℝ) * ∑ v, x u v⌉₊ ≤ ∑ v, rounded D x v u :=
    Nat.ceil_le.mpr (by simpa only [hbal u] using col_round_lower D x u)
  unfold colDef level
  omega

private theorem deficits_eq {V : Type} [Fintype V] [Nonempty V]
    (D : ℕ) (x : V → V → ℝ) (hx : ∀ u v, 0 ≤ x u v)
    (hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u) :
    (∑ u, rowDef D x u) = ∑ u, colDef D x u := by
  have hr (u : V) := row_le_level D x hx u
  have hc (u : V) := col_le_level D x hx hbal u
  have hrow : (∑ u, rowDef D x u) + ∑ u, ∑ v, rounded D x u v =
      ∑ u, level D x u := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    exact Nat.sub_add_cancel (hr u)
  have hcol : (∑ u, colDef D x u) + ∑ u, ∑ v, rounded D x v u =
      ∑ u, level D x u := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    exact Nat.sub_add_cancel (hc u)
  rw [sum_comm] at hcol
  omega

private theorem completed_row {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (root : V) (D : ℕ) (x : V → V → ℝ) (hx : ∀ u v, 0 ≤ x u v) (u : V) :
    (∑ v, completed root D x u v) =
      level D x u + if u = root then ∑ v, colDef D x v else 0 := by
  have hr := row_le_level D x hx u
  have hrow : (∑ v, if v = root then rowDef D x u else 0) = rowDef D x u := by simp
  unfold completed
  rw [sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_irrel, sum_const_zero, add_zero]
  rw [hrow]
  unfold rowDef
  rw [Nat.add_sub_of_le hr]

private theorem completed_col {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (root : V) (D : ℕ) (x : V → V → ℝ) (hx : ∀ u v, 0 ≤ x u v)
    (hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u) (u : V) :
    (∑ v, completed root D x v u) =
      level D x u + if u = root then ∑ v, rowDef D x v else 0 := by
  have hc := col_le_level D x hx hbal u
  have hcol : (∑ v, if v = root then colDef D x u else 0) = colDef D x u := by simp
  unfold completed
  rw [sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_irrel, sum_const_zero, add_zero]
  rw [hcol]
  unfold colDef
  omega

private theorem completed_balance {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (root : V) (D : ℕ) (x : V → V → ℝ) (hx : ∀ u v, 0 ≤ x u v)
    (hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u) (u : V) :
    (∑ v, completed root D x u v) = ∑ v, completed root D x v u := by
  rw [completed_row root D x hx u, completed_col root D x hx hbal u]
  split
  · rw [deficits_eq D x hx hbal]
  · rfl

private abbrev RoundEdge {V : Type} [Fintype V] [DecidableEq V]
    (root : V) (D : ℕ) (x : V → V → ℝ) :=
  Σ u : V, Σ v : V, Fin (completed root D x u v)

private def roundGraph {V : Type} [Fintype V] [DecidableEq V]
    {root : V} {D : ℕ} {x : V → V → ℝ} : RoundEdge root D x → V × V :=
  fun e ↦ (e.1, e.2.1)

private theorem edge_sum {V R : Type} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    (root : V) (D : ℕ) (x : V → V → ℝ) (F : V → V → R) :
    (∑ e : RoundEdge root D x, F (roundGraph e).1 (roundGraph e).2) =
      ∑ u, ∑ v, completed root D x u v • F u v := by
  simp [RoundEdge, roundGraph, Fintype.sum_sigma]

private theorem edge_out_count {V : Type} [Fintype V] [DecidableEq V]
    (root : V) (D : ℕ) (x : V → V → ℝ) (f : V → Bool) :
    (∑ e : RoundEdge root D x,
      if f (roundGraph e).1 = true ∧ f (roundGraph e).2 = false then 1 else 0) =
      ∑ u, ∑ v, if f u = true ∧ f v = false then completed root D x u v else 0 := by
  calc
    _ = ∑ u, ∑ v, completed root D x u v •
        (if f u = true ∧ f v = false then 1 else 0) :=
      edge_sum root D x _
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases h : f u = true ∧ f v = false <;> simp [h]

private theorem completed_cut {V : Type} [Fintype V] [DecidableEq V]
    (root : V) (D : ℕ) (x : V → V → ℝ) (h : ATbal 1 x)
    (f : V → Bool) (hf : ∃ u v, f u ≠ f v) :
    D ≤ ∑ u, ∑ v,
      if f u = true ∧ f v = false then completed root D x u v else 0 := by
  have hsum : (D : ℝ) *
      (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) ≤
      ((∑ u, ∑ v, if f u = true ∧ f v = false then
        completed root D x u v else 0 : ℕ) : ℝ) := by
    push_cast
    simp_rw [mul_sum]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases huv : f u = true ∧ f v = false
    · simp only [huv.1, huv.2, true_and, ↓reduceIte]
      exact (rounded_lower D x u v).trans (by
        unfold completed
        have hb : rounded D x u v ≤
            (rounded D x u v + if v = root then rowDef D x u else 0) +
              if u = root then colDef D x v else 0 := by omega
        exact_mod_cast hb)
    · simp [huv]
  have hout := h.outCut f hf
  have hreal : (D : ℝ) ≤
      ((∑ u, ∑ v, if f u = true ∧ f v = false then
        completed root D x u v else 0 : ℕ) : ℝ) := by
    calc
      (D : ℝ) = (D : ℝ) * 1 := by ring
      _ ≤ (D : ℝ) *
          (∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0) := by
        exact mul_le_mul_of_nonneg_left hout (Nat.cast_nonneg _)
      _ ≤ _ := hsum
  exact_mod_cast hreal

private theorem edge_flux_zero {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (root : V) (D : ℕ) (x : V → V → ℝ) (h : ATbal 1 x)
    (f : V → Bool) :
    flux roundGraph (fun _ : RoundEdge root D x ↦ 1) f = 0 := by
  let q : V → ℤ := fun u ↦ if f u = true then 1 else 0
  unfold flux
  calc
    (∑ e : RoundEdge root D x,
        ((1 : ℕ) : ℤ) *
          ((if f (roundGraph e).1 = true then (1 : ℤ) else 0) -
            if f (roundGraph e).2 = true then (1 : ℤ) else 0)) =
        ∑ u, ∑ v, completed root D x u v •
          (((1 : ℕ) : ℤ) *
            ((if f u = true then (1 : ℤ) else 0) -
              if f v = true then (1 : ℤ) else 0)) := by
      simpa only using edge_sum root D x (fun u v ↦
        ((1 : ℕ) : ℤ) *
          ((if f u = true then (1 : ℤ) else 0) -
            if f v = true then (1 : ℤ) else 0))
    _ = ∑ u, ∑ v, (completed root D x u v : ℤ) * (q u - q v) := by
      simp [q, nsmul_eq_mul]
    _ = 0 := by
      calc
        _ = (∑ u, ((∑ v, completed root D x u v : ℕ) : ℤ) * q u) -
            ∑ v, ((∑ u, completed root D x u v : ℕ) : ℤ) * q v := by
          simp_rw [mul_sub, sum_sub_distrib]
          congr 1
          · apply sum_congr rfl
            intro u _
            push_cast
            rw [sum_mul]
          · rw [sum_comm]
            apply sum_congr rfl
            intro v _
            push_cast
            rw [sum_mul]
        _ = 0 := by
          apply sub_eq_zero.mpr
          apply sum_congr rfl
          intro u _
          rw [completed_balance root D x (fun a b ↦ (h.box a b).1) h.balance u]

private theorem round_spanning {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (root : V) (D : ℕ) (hD : 2 ≤ D) (x : V → V → ℝ) (h : ATbal 1 x) :
    Spanning roundGraph (fun _ : RoundEdge root D x ↦ 1) := by
  constructor
  · exact edge_flux_zero root D x h
  · intro f hf
    have hout : D ≤ ∑ e : RoundEdge root D x,
        if f (roundGraph e).1 = true ∧ f (roundGraph e).2 = false then 1 else 0 := by
      rw [edge_out_count]
      exact completed_cut root D x h f hf
    have hsub : (∑ e : RoundEdge root D x,
        if f (roundGraph e).1 = true ∧ f (roundGraph e).2 = false then 1 else 0) ≤
        variation roundGraph (fun _ : RoundEdge root D x ↦ 1) f := by
      unfold variation
      apply sum_le_sum
      intro e _
      cases hs : f (roundGraph e).1 <;> cases ht : f (roundGraph e).2 <;>
        simp [hs, ht]
    omega

private def overhead {V : Type} [Fintype V]
    (root : V) (c : V → V → ℝ) : ℝ :=
  (∑ u, ∑ v, c u v) + Fintype.card V * ((∑ u, c u root) + ∑ v, c root v)

private theorem completed_cost_expand {V : Type} [Fintype V] [DecidableEq V]
    (root : V) (D : ℕ) (x c : V → V → ℝ) :
    (∑ u, ∑ v, c u v * completed root D x u v) =
      (∑ u, ∑ v, c u v * rounded D x u v) +
        (∑ u, c u root * rowDef D x u) +
        ∑ v, c root v * colDef D x v := by
  have hrow : (∑ u, ∑ v,
      c u v * ((if v = root then rowDef D x u else 0 : ℕ) : ℝ)) =
      ∑ u, c u root * rowDef D x u := by
    apply sum_congr rfl
    intro u _
    rw [sum_eq_single root]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  have hcol : (∑ u, ∑ v,
      c u v * ((if u = root then colDef D x v else 0 : ℕ) : ℝ)) =
      ∑ v, c root v * colDef D x v := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [sum_eq_single root]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  calc
    _ = ∑ u : V, ∑ v : V,
        ((c u v * rounded D x u v +
          c u v * (if v = root then rowDef D x u else 0)) +
          c u v * (if u = root then colDef D x v else 0)) := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      unfold completed
      push_cast
      ring
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [hrow, hcol]

private theorem rounded_cost_le {V : Type} [Fintype V]
    (D : ℕ) (x c : V → V → ℝ)
    (hx : ∀ u v, 0 ≤ x u v) (hc : ∀ u v, 0 ≤ c u v) :
    (∑ u, ∑ v, c u v * rounded D x u v) ≤
      (D : ℝ) * (∑ u, ∑ v, c u v * x u v) + ∑ u, ∑ v, c u v := by
  calc
    ∑ u, ∑ v, c u v * (rounded D x u v : ℝ) ≤
        ∑ u, ∑ v, c u v * ((D : ℝ) * x u v + 1) := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (le_of_lt (rounded_lt D x hx u v)) (hc u v)
    _ = (D : ℝ) * (∑ u, ∑ v, c u v * x u v) + ∑ u, ∑ v, c u v := by
      calc
        _ = ∑ u, ∑ v, ((D : ℝ) * (c u v * x u v) + c u v) := by
          apply sum_congr rfl
          intro u _
          apply sum_congr rfl
          intro v _
          ring
        _ = _ := by
          simp_rw [sum_add_distrib, ← mul_sum]

private theorem correction_cost_le {V : Type} [Fintype V] [Nonempty V]
    (root : V) (D : ℕ) (x c : V → V → ℝ)
    (hc : ∀ u v, 0 ≤ c u v)
    (hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u) :
    (∑ u, c u root * rowDef D x u) + (∑ v, c root v * colDef D x v) ≤
      Fintype.card V * ((∑ u, c u root) + ∑ v, c root v) := by
  have hr : (∑ u, c u root * rowDef D x u) ≤
      Fintype.card V * ∑ u, c u root := by
    calc
      _ ≤ ∑ u, c u root * Fintype.card V := by
        apply sum_le_sum
        intro u _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast rowDef_le_card D x u) (hc u root)
      _ = _ := by rw [mul_sum]; simp [mul_comm]
  have hcol : (∑ v, c root v * colDef D x v) ≤
      Fintype.card V * ∑ v, c root v := by
    calc
      _ ≤ ∑ v, c root v * Fintype.card V := by
        apply sum_le_sum
        intro v _
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast colDef_le_card D x hbal v) (hc root v)
      _ = _ := by rw [mul_sum]; simp [mul_comm]
  nlinarith

private theorem completed_cost_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (root : V) (D : ℕ) (x c : V → V → ℝ)
    (hx : ∀ u v, 0 ≤ x u v) (hc : ∀ u v, 0 ≤ c u v)
    (hbal : ∀ u, (∑ v, x u v) = ∑ v, x v u) :
    (∑ u, ∑ v, c u v * completed root D x u v) ≤
      (D : ℝ) * (∑ u, ∑ v, c u v * x u v) + overhead root c := by
  rw [completed_cost_expand]
  have hb := rounded_cost_le D x c hx hc
  have hd := correction_cost_le root D x c hc hbal
  unfold overhead
  linarith

/-- A balanced point gives a finite Eulerian multigraph with a controlled cost. -/
theorem eulerian_round {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (c : V → V → ℝ) (hc : ∀ u v, 0 ≤ c u v)
    (x : V → V → ℝ) (h : ATbal 1 x) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ (E : Type) (_ : Fintype E) (g : E → V × V),
      Nonempty E ∧ Spanning g (fun _ ↦ 1) ∧
      (∀ f : V → Bool, (∃ a b, f a ≠ f b) →
        (D : ℝ) ≤ ∑ e, if f (g e).1 = true ∧ f (g e).2 = false then (1 : ℝ) else 0) ∧
      (∑ e, c (g e).1 (g e).2) ≤
        D * ((∑ u, ∑ v, c u v * x u v) + ε) := by
  classical
  let root : V := Classical.choice inferInstance
  have hnonempty : Nonempty V := inferInstance
  have hoverhead : 0 ≤ overhead root c := by
    unfold overhead
    apply add_nonneg
    · exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hc u v
    · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
        (sum_nonneg fun u _ ↦ hc u root) (sum_nonneg fun v _ ↦ hc root v))
  obtain ⟨k, hk⟩ := Archimedean.arch (overhead root c) hε
  let D := k + 2
  have hD : 2 ≤ D := by simp [D]
  have hcostSlack : overhead root c ≤ (D : ℝ) * ε := by
    have hk' : overhead root c ≤ (k : ℝ) * ε := by
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hk
    dsimp only [D]
    push_cast
    nlinarith
  let E := RoundEdge root D x
  let g : E → V × V := roundGraph
  have hE : Nonempty E := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    let f : V → Bool := fun u ↦ decide (u = a)
    have hf : ∃ u v, f u ≠ f v := by
      refine ⟨a, b, ?_⟩
      simp [f, hab, Ne.symm hab]
    have hout : D ≤ ∑ e : E,
        if f (g e).1 = true ∧ f (g e).2 = false then 1 else 0 := by
      change D ≤ ∑ e : RoundEdge root D x,
        if f (roundGraph e).1 = true ∧ f (roundGraph e).2 = false then 1 else 0
      rw [edge_out_count]
      exact completed_cut root D x h f hf
    by_contra hn
    letI : IsEmpty E := not_nonempty_iff.mp hn
    simp only [sum_of_isEmpty] at hout
    omega
  refine ⟨D, hD, E, inferInstance, g, hE, ?_, ?_, ?_⟩
  · exact round_spanning root D hD x h
  · intro f hf
    have hout : D ≤ ∑ e : E,
        if f (g e).1 = true ∧ f (g e).2 = false then 1 else 0 := by
      change D ≤ ∑ e : RoundEdge root D x,
        if f (roundGraph e).1 = true ∧ f (roundGraph e).2 = false then 1 else 0
      rw [edge_out_count]
      exact completed_cut root D x h f hf
    exact_mod_cast hout
  · have hmatrix := completed_cost_le root D x c
      (fun u v ↦ (h.box u v).1) hc h.balance
    have hedge : (∑ e : E, c (g e).1 (g e).2) =
        ∑ u, ∑ v, c u v * completed root D x u v := by
      change (∑ e : RoundEdge root D x, c (roundGraph e).1 (roundGraph e).2) = _
      rw [edge_sum]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      simp [nsmul_eq_mul, mul_comm]
    rw [hedge]
    calc
      _ ≤ (D : ℝ) * (∑ u, ∑ v, c u v * x u v) + overhead root c := hmatrix
      _ ≤ (D : ℝ) * ((∑ u, ∑ v, c u v * x u v) + ε) := by
        nlinarith

#print axioms eulerian_round

end

end DirectedGap
