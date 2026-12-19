import RailCutWeight
import RailEdgeCount

/-!
# Omitted rail steps

A missing supported step separates the two parts of its rail.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}

def railCut {V : Type} [Fintype V] (f : V → V → ℕ) (g : V → Bool) : ℕ :=
  ∑ u ∈ univ.filter (fun u => g u = true),
    ∑ v ∈ univ.filter (fun v => g v = false), f u v

theorem rail_shore_weight (hR : ∀ p, p.1 ≠ (R p).1)
    (hv : Value r R x) (hx : SubtourFeasible x) (i : I) :
    cutWeight x (univ.filter fun u : City I n => u.1 = i) = 2 := by
  let S : Finset (City I n) := univ.filter fun u => u.1 = i
  have hline (j : I) : line (CutObjectives.delta S) (rails n j) = 0 := by
    rw [rails, line_ofFn]
    apply sum_eq_zero
    intro s _
    simp [S, CutObjectives.delta]
  have hterm (p : I × Bool) :
      CutObjectives.delta S (tip n p) (tip n (R p)) =
        (if p.1 = i then 1 else 0) + (if (R p).1 = i then 1 else 0) := by
    by_cases hp : p.1 = i <;> by_cases hq : (R p).1 = i
    all_goals simp [S, CutObjectives.delta, tip, hp, hq]
    exact False.elim (hR p (hp.trans hq.symm))
  have hfirst : (∑ p : I × Bool, if p.1 = i then (1 : ℝ) else 0) = 2 := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single i]
    · norm_num [Fintype.sum_bool]
    · intro j hj
      simp [hj]
  have hsecond : (∑ p : I × Bool, if (R p).1 = i then (1 : ℝ) else 0) = 2 := by
    rw [show (∑ p : I × Bool, if (R p).1 = i then (1 : ℝ) else 0) =
        ∑ p : I × Bool, if p.1 = i then (1 : ℝ) else 0 from
      Equiv.sum_comp R (fun p : I × Bool => if p.1 = i then (1 : ℝ) else 0)]
    exact hfirst
  have hport : portSum r (rails n) R (CutObjectives.delta S) = 4 := by
    unfold portSum
    simp_rw [portCity_rails, hterm]
    rw [sum_add_distrib, hfirst, hsecond]
    norm_num
  have hvalue := hv (CutObjectives.delta S) (CutObjectives.delta_symm S)
  rw [CutObjectives.objective_delta hx.symm S] at hvalue
  simp_rw [hline] at hvalue
  rw [sum_const_zero, zero_add, hport] at hvalue
  norm_num at hvalue
  simpa [S] using hvalue

/-- A walk must enter both sides of a missing step from outside the rail. -/
theorem rail_omission (hR : ∀ p, p.1 ≠ (R p).1)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (f : City I n → City I n → ℕ) (hf : ∀ u v, f u v = f v u)
    (hsupp : ∀ u v, 0 < f u v → 0 < x u v)
    (hcut : ∀ g : City I n → Bool, PathSubtour.Nonconstant g → 2 ≤ railCut f g) (i : I) :
    2 + 2 * (if ∃ s : Fin n, f (i, s.castSucc) (i, s.succ) = 0 then 1 else 0) ≤
      railCut f (fun u => decide (u.1 = i)) := by
  split
  next h =>
    obtain ⟨s, hs⟩ := h
    let A := fun u : City I n => decide (u.1 = i ∧ u.2.val ≤ s.val)
    let B := fun u : City I n => decide (u.1 = i ∧ s.val < u.2.val)
    have hA : PathSubtour.Nonconstant A := ⟨(i, 0), (i, Fin.last n), by simp [A, s.isLt]⟩
    have hB : PathSubtour.Nonconstant B := ⟨(i, 0), (i, Fin.last n), by simp [B, s.isLt]⟩
    have hz (a b : Fin (n + 1)) (ha : a.val ≤ s.val) (hb : s.val < b.val) :
        f (i, a) (i, b) = 0 := by
      by_contra h
      have := rail_neighbor hx hv hR (hsupp _ _ (Nat.pos_of_ne_zero h))
      rw [show a = s.castSucc from Fin.ext (by rw [Fin.coe_castSucc]; omega),
          show b = s.succ from Fin.ext (by rw [Fin.val_succ]; omega)] at h
      exact h hs
    have hsum : railCut f A + railCut f B = railCut f (fun u => decide (u.1 = i)) := by
      unfold railCut
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      rintro ⟨a, t⟩ _
      by_cases hai : a = i
      · subst a
        by_cases ht : t.val ≤ s.val
        · simp only [A, B, ↓reduceIte, decide_eq_true_eq, true_and, ht, not_lt.mpr ht,
            decide_true, decide_false, Bool.false_eq_true, add_zero]
          apply sum_congr rfl
          rintro ⟨b, u⟩ _
          by_cases hbi : b = i
          · subst b
            rcases le_or_gt u.val s.val with hu | hu
            · simp [hu]
            · simp [hz t u ht hu]
          · simp [hbi]
        · have hlt := lt_of_not_ge ht
          simp only [A, B, ↓reduceIte, decide_eq_true_eq, true_and, ht, hlt, decide_true,
            decide_false, Bool.false_eq_true, zero_add]
          apply sum_congr rfl
          rintro ⟨b, u⟩ _
          by_cases hbi : b = i
          · subst b
            rcases le_or_gt u.val s.val with hu | hu
            · simp [hf (i, t) (i, u), hz u t hu hlt]
            · simp [hu]
          · simp [hbi]
      · simp [A, B, hai]
    rw [← hsum]
    exact add_le_add (hcut A hA) (hcut B hB)
  next =>
    have hne := (hR (i, false)).symm
    simp only [mul_zero, add_zero]
    exact hcut _ ⟨(i, 0), ((R (i, false)).1, 0), by simp [hne]⟩

#print axioms rail_shore_weight
#print axioms rail_omission

end
end RailBridge.Subdivision
