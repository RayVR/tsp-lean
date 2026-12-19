import CubicCuts
import TriangleUniformPorts

/-!
# Cut counts on a set of triangles

Give each selected triangle its majority color.
Give all other triangles color zero.
Each change of color at a label contributes two incidences to the bound.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {D : Finset I}

omit [Fintype I] in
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
    obtain ⟨h₀,h₁,_⟩ := (matching_cases hd p).resolve_left
      (fun a => a.2.2 h) |>.resolve_left (fun a => a.2.2 h)
    have hc (q : I × Bool) (hq : W q = true) (ha : q.1 ∉ D) :=
      unmarked_color htri hd q ha (hz q hq) (hz (R (R q)) (by rw [hw,hw,hq]))
    exact hne ((hc p hs h₀).symm.trans ((majority_rotate R z htri p).trans
      (hc (R p) (by rwa [hw]) h₁)))
  simpa [available,oddBit,hother] using hn

theorem available_charge (htri : ∀ p, R (R (R p)) = p)
    (hd : Matching R D) (W : I × Bool → Bool) (hw : ∀ p, W (R p) = W p)
    (o z : I → Bool)
    (hz : ∀ p, W p = true → oddBit R D o p = true → z p.1 = z (R p).1)
    (h4 : 4 ≤ (univ.filter fun i =>
      (W (i,false) && majority R z (i,false)) ≠ (W (i,true) && majority R z (i,true))).card) :
    8 ≤ (univ.filter fun p => W p = true ∧ available R D o p = true ∧
        z p.1 ≠ z (R p).1).card +
      2 * (univ.filter fun p => W p = false ∧ z p.1 = true).card := by
  let f (p : I × Bool) := W p && majority R z p
  let d (p : I × Bool) := if f p ≠ z p.1 then 1 else 0
  let a (p : I × Bool) := if W p = true ∧ available R D o p = true ∧
      z p.1 ≠ z (R p).1 then 1 else 0
  let n (p : I × Bool) := if W p = false ∧ z p.1 = true then 1 else 0
  have hsum : 4 ≤ ∑ p, d p := by
    rw [Fintype.sum_prod_type]
    change 4 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card at h4
    rw [card_filter] at h4
    apply h4.trans
    apply sum_le_sum
    intro i _
    rw [Fintype.sum_bool]
    simp only [d]
    cases f (i,false) <;> cases f (i,true) <;> cases z i <;> decide
  have hlocal (p) : d p + d (R p) ≤ a p + n p + n (R p) := by
    have he : f (R p) = f p := by simp only [f,hw,← majority_rotate R z htri p]
    simp only [d,he,a,n,hw]
    cases hs : W p
    · cases h₀ : z p.1 <;> cases h₁ : z (R p).1 <;> simp [f,hs,h₀,h₁]
    by_cases hne : z p.1 ≠ z (R p).1
    · have hav := crossing_available htri hd W hw o z hz p hs hne
      cases f p <;> cases h₀ : z p.1 <;> cases h₁ : z (R p).1 <;>
        simp [h₀,h₁,hav] at hne ⊢
    have heq := not_ne_iff.mp hne
    simp [f,hs,majority,heq]
  have h := sum_le_sum (s := univ) (fun p _ => hlocal p)
  simp only [sum_add_distrib,Equiv.sum_comp R d,Equiv.sum_comp R n] at h
  rw [card_filter,card_filter]
  change 8 ≤ ∑ p, a p + 2 * ∑ p, n p
  omega

#print axioms available_charge

end
end CutParityLaw.Triangles
