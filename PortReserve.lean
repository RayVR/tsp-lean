import ThirdsPoint

/-!
# Fractional perfect matching with two reserve vertices at each site

Each rail connects two ports at different sites.
Each site has degree three or more and two reserve vertices.
The matching matrix gives weight `2 / 3` to each rail.
At a site of degree `d`, the matrix gives weight `2 / d` to each port-reserve pair.
The matrix divides the other weight equally across different ports at the same site.
Under the degree, loopless, and bridgeless conditions, this matrix is an
`OddMatching.Point`.
-/

namespace RailBridge

open Finset FractionalCuts
open scoped BigOperators

section Degree

variable {I V : Type} [Fintype I] [DecidableEq V]

/-- The degree counts the ports at site `v`. -/
def reserveDegree (site : I × Bool → V) (v : V) : ℕ :=
  (univ.filter fun p => site p = v).card

end Degree

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- The matrix has degree two on the ports and two reserve vertices per site. -/
def reservePoint (site : I × Bool → V) :
    (I × Bool) ⊕ (V × Bool) → (I × Bool) ⊕ (V × Bool) → ℝ
  | .inl p, .inl q =>
      if q = (p.1, !p.2) then (2 / 3 : ℝ)
      else if site p = site q ∧ p ≠ q then
        4 * ((reserveDegree site (site p) : ℝ) - 3) /
          (3 * (reserveDegree site (site p) : ℝ) *
            ((reserveDegree site (site p) : ℝ) - 1))
      else 0
  | .inl p, .inr d =>
      if site p = d.1 then 2 / (reserveDegree site d.1 : ℝ) else 0
  | .inr d, .inl p =>
      if site p = d.1 then 2 / (reserveDegree site d.1 : ℝ) else 0
  | .inr _, .inr _ => 0

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
lemma rail_ne_site (site : I × Bool → V)
    (hloop : ∀ i, site (i, false) ≠ site (i, true))
    (p q : I × Bool) (hq : q = (p.1, !p.2)) : site p ≠ site q := by
  subst hq
  rcases p with ⟨i, b⟩
  cases b with
  | false => exact hloop i
  | true => exact (hloop i).symm

omit [Fintype V] in
lemma reservePoint_inl_inl (site : I × Bool → V)
    (hloop : ∀ i, site (i, false) ≠ site (i, true))
    (p q : I × Bool) :
    reservePoint site (.inl p) (.inl q) =
      (if q = (p.1, !p.2) then (2 / 3 : ℝ) else 0) +
      (if site p = site q ∧ p ≠ q then
        4 * ((reserveDegree site (site p) : ℝ) - 3) /
          (3 * (reserveDegree site (site p) : ℝ) *
            ((reserveDegree site (site p) : ℝ) - 1))
       else 0) := by
  simp only [reservePoint]
  by_cases hq : q = (p.1, !p.2)
  · have hns : ¬ (site p = site q ∧ p ≠ q) := fun h => rail_ne_site site hloop p q hq h.1
    rw [if_pos hq, if_pos hq, if_neg hns, add_zero]
  · rw [if_neg hq, if_neg hq, zero_add]

omit [Fintype V] in
lemma reservePoint_symm (site : I × Bool → V)
    (u w : (I × Bool) ⊕ (V × Bool)) :
    reservePoint site u w = reservePoint site w u := by
  cases u with
  | inl p =>
    cases w with
    | inl q =>
      simp only [reservePoint]
      by_cases hq : q = (p.1, !p.2)
      · have hp : p = (q.1, !q.2) := (rail_flip_iff p q).mp hq
        rw [if_pos hq, if_pos hp]
      · have hp : p ≠ (q.1, !q.2) := fun h => hq ((rail_flip_iff p q).mpr h)
        simp only [hq, hp, ↓reduceIte]
        by_cases h : site p = site q ∧ p ≠ q
        · have h' : site q = site p ∧ q ≠ p := ⟨h.1.symm, h.2.symm⟩
          rw [if_pos h, if_pos h', h.1]
        · have h' : ¬ (site q = site p ∧ q ≠ p) := fun hq' => h ⟨hq'.1.symm, hq'.2.symm⟩
          rw [if_neg h, if_neg h']
    | inr d => rfl
  | inr d =>
    cases w with
    | inl p => rfl
    | inr e => rfl

omit [Fintype V] in
lemma reservePoint_diag (site : I × Bool → V)
    (u : (I × Bool) ⊕ (V × Bool)) :
    reservePoint site u u = 0 := by
  cases u with
  | inl p =>
    rcases p with ⟨i, b⟩
    cases b <;> simp [reservePoint]
  | inr d => rfl

omit [Fintype V] in
lemma reservePoint_nonneg (site : I × Bool → V)
    (hdeg : ∀ v, 3 ≤ reserveDegree site v)
    (u w : (I × Bool) ⊕ (V × Bool)) :
    0 ≤ reservePoint site u w := by
  cases u with
  | inl p =>
    cases w with
    | inl q =>
      simp only [reservePoint]
      split_ifs
      · norm_num
      · have hd : (3 : ℝ) ≤ (reserveDegree site (site p) : ℝ) := by
          exact_mod_cast hdeg (site p)
        have hnum : 0 ≤ 4 * ((reserveDegree site (site p) : ℝ) - 3) := by linarith
        have hden : 0 ≤ 3 * (reserveDegree site (site p) : ℝ) *
            ((reserveDegree site (site p) : ℝ) - 1) := by nlinarith
        exact div_nonneg hnum hden
      · exact le_rfl
    | inr d =>
      simp only [reservePoint]
      split_ifs
      · positivity
      · exact le_rfl
  | inr d =>
    cases w with
    | inl p =>
      simp only [reservePoint]
      split_ifs
      · positivity
      · exact le_rfl
    | inr e => exact le_rfl

lemma reservePoint_row (site : I × Bool → V)
    (hdeg : ∀ v, 3 ≤ reserveDegree site v)
    (hloop : ∀ i, site (i, false) ≠ site (i, true))
    (u : (I × Bool) ⊕ (V × Bool)) :
    ∑ w, reservePoint site u w = 2 := by
  rw [Fintype.sum_sum_type]
  cases u with
  | inr d =>
    rcases d with ⟨v, t⟩
    simp only [reservePoint, sum_const_zero, add_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (reserveDegree site v : ℝ) * (2 / (reserveDegree site v : ℝ)) = 2
    have hd : (reserveDegree site v : ℝ) ≠ 0 := by
      have h3 : (3 : ℝ) ≤ (reserveDegree site v : ℝ) := by exact_mod_cast hdeg v
      linarith
    field_simp
  | inl p =>
    let v : V := site p
    have hv3 : 3 ≤ reserveDegree site v := hdeg v
    have hd3 : (3 : ℝ) ≤ (reserveDegree site v : ℝ) := by exact_mod_cast hv3
    have hd0 : (reserveDegree site v : ℝ) ≠ 0 := by linarith
    have hd1 : (reserveDegree site v : ℝ) - 1 ≠ 0 := by linarith
    have hinl :
        ∑ q : I × Bool, reservePoint site (.inl p) (.inl q) =
          (2 / 3 : ℝ) +
          ((reserveDegree site v : ℝ) - 1) *
            (4 * ((reserveDegree site v : ℝ) - 3) /
              (3 * (reserveDegree site v : ℝ) *
                ((reserveDegree site v : ℝ) - 1))) := by
      simp_rw [reservePoint_inl_inl site hloop p]
      rw [sum_add_distrib]
      have hrail : (∑ q : I × Bool, if q = (p.1, !p.2) then (2 / 3 : ℝ) else 0) = 2 / 3 := by
        simp
      let C : Finset (I × Bool) := univ.filter fun q => site q = v
      have hpC : p ∈ C := by simp [C, v]
      have hfilt : univ.filter (fun q => site p = site q ∧ p ≠ q) = C.erase p := by
        ext q
        simp [C, v, eq_comm, ne_comm, and_comm]
      have hcard_erase : ((C.erase p).card : ℝ) = (reserveDegree site v : ℝ) - 1 := by
        rw [card_erase_of_mem hpC]
        change ((reserveDegree site v - 1 : ℕ) : ℝ) = (reserveDegree site v : ℝ) - 1
        rw [Nat.cast_sub (by omega)]
        norm_num
      have hport :
          (∑ q : I × Bool,
            if site p = site q ∧ p ≠ q then
              4 * ((reserveDegree site (site p) : ℝ) - 3) /
                (3 * (reserveDegree site (site p) : ℝ) *
                  ((reserveDegree site (site p) : ℝ) - 1))
            else 0) =
          ((reserveDegree site v : ℝ) - 1) *
            (4 * ((reserveDegree site v : ℝ) - 3) /
              (3 * (reserveDegree site v : ℝ) *
                ((reserveDegree site v : ℝ) - 1))) := by
        rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, hcard_erase]
      rw [hrail, hport]
    have hinr :
        ∑ d : V × Bool, reservePoint site (.inl p) (.inr d) =
          4 / (reserveDegree site v : ℝ) := by
      simp only [reservePoint]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [sum_add_distrib]
      have hhalf :
          (∑ w : V, if site p = w then 2 / (reserveDegree site w : ℝ) else 0) =
            2 / (reserveDegree site v : ℝ) := by
        simp [v]
      rw [hhalf]
      ring
    rw [hinl, hinr]
    field_simp
    ring

end

end RailBridge
