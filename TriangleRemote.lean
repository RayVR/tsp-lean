import CubicCuts
import TriangleUniformPorts

/-!
# Charge bounds on a set of triangles

Give each selected triangle its majority color.
Give all other triangles color zero.
Each separated label gives two units to the charge bound.
Each unseparated label with a color mismatch gives four units to the charge bound.
A cut with four or more separated labels gives eight units directly from the three-label budget.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {D : Finset I}

omit [Fintype I] in
/-- If adjacent odd edges keep the color, the majority color on an unmarked port is equal to the label color. -/
theorem unmarked_color (htri : ∀ p, R (R (R p)) = p)
    (hd : Matching R D) {o z : I → Bool} (p : I × Bool) (hu : p.1 ∉ D)
    (h₀ : oddBit R D o p = true → z p.1 = z (R p).1)
    (h₂ : oddBit R D o (R (R p)) = true → z (R (R p)).1 = z (R (R (R p))).1) :
    majority R z p = z p.1 := by
  unfold majority
  split
  · rfl
  next h =>
    have hfalse : oddBit R D o p = false := Bool.eq_false_of_not_eq_true (mt h₀ h)
    have hn := (odd_pair htri hd o p).mpr hu
    rw [hfalse] at hn
    rw [htri] at h₂
    exact h₂ (by cases hx : oddBit R D o (R (R p)) <;> simp_all)

omit [Fintype I] in
/-- In a selected triangle, a change of color can occur only on an available edge. -/
theorem crossing_available (htri : ∀ p, R (R (R p)) = p)
    (hd : Matching R D) (W : I × Bool → Bool) (hw : ∀ p, W (R p) = W p)
    (o z : I → Bool)
    (hz : ∀ p, W p = true → oddBit R D o p = true → z p.1 = z (R p).1)
    (p : I × Bool) (hs : W p = true) (hne : z p.1 ≠ z (R p).1) :
    available R D o p = true := by
  have hn := Bool.eq_false_of_not_eq_true (mt (hz p hs) hne)
  have hother : (R (R p)).1 ∉ D := by
    intro h
    obtain ⟨h₀, h₁, _⟩ := (matching_cases hd p).resolve_left
      (fun a => a.2.2 h) |>.resolve_left (fun a => a.2.2 h)
    have hc (q : I × Bool) (hq : W q = true) (ha : q.1 ∉ D) :=
      unmarked_color htri hd q ha (hz q hq) (hz (R (R q)) (by rw [hw, hw, hq]))
    exact hne ((hc p hs h₀).symm.trans ((majority_rotate R z htri p).trans
      (hc (R p) (by rwa [hw]) h₁)))
  simpa [available, oddBit, hother] using hn

/-- Each separated label gives two units, and each unseparated mismatch gives four units. -/
theorem available_charge_bound (htri : ∀ p, R (R (R p)) = p)
    (hd : Matching R D) (W : I × Bool → Bool) (hw : ∀ p, W (R p) = W p)
    (o z : I → Bool)
    (hz : ∀ p, W p = true → oddBit R D o p = true → z p.1 = z (R p).1) :
    2 * (univ.filter fun i =>
          (W (i, false) && majority R z (i, false)) ≠
            (W (i, true) && majority R z (i, true))).card +
      4 * (univ.filter fun i =>
          (W (i, false) && majority R z (i, false)) =
            (W (i, true) && majority R z (i, true)) ∧
          z i ≠ (W (i, false) && majority R z (i, false))).card ≤
    (univ.filter fun p => W p = true ∧ available R D o p = true ∧
        z p.1 ≠ z (R p).1).card +
      2 * (univ.filter fun p => W p = false ∧ z p.1 = true).card := by
  let f (p : I × Bool) := W p && majority R z p
  let d (p : I × Bool) := if f p ≠ z p.1 then 1 else 0
  let a (p : I × Bool) := if W p = true ∧ available R D o p = true ∧
      z p.1 ≠ z (R p).1 then 1 else 0
  let n (p : I × Bool) := if W p = false ∧ z p.1 = true then 1 else 0
  have hsum :
      (univ.filter fun i => f (i, false) ≠ f (i, true)).card +
        2 * (univ.filter fun i =>
          f (i, false) = f (i, true) ∧ z i ≠ f (i, false)).card =
      ∑ p, d p := by
    rw [Fintype.sum_prod_type, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [d]
    cases f (i, false) <;> cases f (i, true) <;> cases z i <;> decide
  have hlocal (p) : d p + d (R p) ≤ a p + n p + n (R p) := by
    have he : f (R p) = f p := by simp only [f, hw, ← majority_rotate R z htri p]
    simp only [d, he, a, n, hw]
    cases hs : W p
    · cases h₀ : z p.1 <;> cases h₁ : z (R p).1 <;> simp [f, hs, h₀, h₁]
    by_cases hne : z p.1 ≠ z (R p).1
    · have hav := crossing_available htri hd W hw o z hz p hs hne
      cases f p <;> cases h₀ : z p.1 <;> cases h₁ : z (R p).1 <;>
        simp [h₀, h₁, hav] at hne ⊢
    have heq := not_ne_iff.mp hne
    simp [f, hs, majority, heq]
  have h := sum_le_sum (s := univ) (fun p _ => hlocal p)
  simp only [sum_add_distrib, Equiv.sum_comp R d, Equiv.sum_comp R n] at h
  have ha : ∑ p, a p =
      (univ.filter fun p => W p = true ∧ available R D o p = true ∧
        z p.1 ≠ z (R p).1).card := (card_filter _ _).symm
  have hn : ∑ p, n p =
      (univ.filter fun p => W p = false ∧ z p.1 = true).card := (card_filter _ _).symm
  dsimp only [f] at hsum
  omega

/-- A cut with three or more separated labels gives eight units, or it is tight with six units. -/
theorem available_budget (htri : ∀ p, R (R (R p)) = p)
    (hd : Matching R D) (W : I × Bool → Bool) (hw : ∀ p, W (R p) = W p)
    (o z : I → Bool)
    (hz : ∀ p, W p = true → oddBit R D o p = true → z p.1 = z (R p).1)
    (h3 : 3 ≤ (univ.filter fun i =>
      (W (i, false) && majority R z (i, false)) ≠
        (W (i, true) && majority R z (i, true))).card) :
    8 ≤ (univ.filter fun p => W p = true ∧ available R D o p = true ∧
          z p.1 ≠ z (R p).1).card +
        2 * (univ.filter fun p => W p = false ∧ z p.1 = true).card ∨
    ((univ.filter fun i =>
        (W (i, false) && majority R z (i, false)) ≠
          (W (i, true) && majority R z (i, true))).card = 3 ∧
      (∀ i, (W (i, false) && majority R z (i, false)) =
            (W (i, true) && majority R z (i, true)) →
          z i = (W (i, false) && majority R z (i, false))) ∧
      6 ≤ (univ.filter fun p => W p = true ∧ available R D o p = true ∧
            z p.1 ≠ z (R p).1).card +
          2 * (univ.filter fun p => W p = false ∧ z p.1 = true).card) := by
  let f (p : I × Bool) := W p && majority R z p
  let S := univ.filter fun i => f (i, false) ≠ f (i, true)
  let M := univ.filter fun i => f (i, false) = f (i, true) ∧ z i ≠ f (i, false)
  have hbound := available_charge_bound htri hd W hw o z hz
  change 2 * S.card + 4 * M.card ≤ _ at hbound
  change 3 ≤ S.card at h3
  by_cases h4 : 4 ≤ S.card
  · exact Or.inl (by omega)
  by_cases hM : 0 < M.card
  · exact Or.inl (by omega)
  right
  change S.card = 3 ∧
    (∀ i, f (i, false) = f (i, true) → z i = f (i, false)) ∧
    6 ≤ _
  refine ⟨by omega, ?_, by omega⟩
  intro i hsame
  by_cases hzi : z i = f (i, false)
  · exact hzi
  · exact False.elim (hM (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hsame, hzi⟩⟩))

/-- A cut with four or more separated labels gives a charge bound of eight units. -/
theorem available_charge (htri : ∀ p, R (R (R p)) = p)
    (hd : Matching R D) (W : I × Bool → Bool) (hw : ∀ p, W (R p) = W p)
    (o z : I → Bool)
    (hz : ∀ p, W p = true → oddBit R D o p = true → z p.1 = z (R p).1)
    (h4 : 4 ≤ (univ.filter fun i =>
      (W (i, false) && majority R z (i, false)) ≠
        (W (i, true) && majority R z (i, true))).card) :
    8 ≤ (univ.filter fun p => W p = true ∧ available R D o p = true ∧
        z p.1 ≠ z (R p).1).card +
      2 * (univ.filter fun p => W p = false ∧ z p.1 = true).card := by
  rcases available_budget htri hd W hw o z hz (by omega) with h8 | ⟨h3, _, _⟩
  · exact h8
  · omega

#print axioms available_charge_bound
#print axioms available_budget
#print axioms available_charge

end
end CutParityLaw.Triangles
