import SupportCharge

/-!
An edge of value one reduces the path objective to the unit lower bound.
A nonnegative vertex potential then gives an upper bound for a new symmetric metric.
-/

namespace FractionalCuts
open Finset

/-- A nonnegative vertex potential gives an upper bound for a symmetric metric when one edge has value one. -/
theorem path_support_gauge {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}
    (hx : SubtourFeasible x) (hc : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hs : ∀ u v, c u v = c v u) (s t : V) (he : x s t = 1)
    (hv : objective c x = (Fintype.card V : ℝ) + c s t - 1)
    (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hub : ∀ u v, c u v = 1 → w u v ≤ 1 + p u + p v) :
    objective w x ≤ (Fintype.card V : ℝ) + w s t - 1 + 2 * ∑ v, p v := by
  have hst : s ≠ t := by
    intro h
    subst h
    linarith [hx.diag_zero s]
  let rep (d : V → V → ℝ) (u v : V) : ℝ :=
    if u = s ∧ v = t ∨ u = t ∧ v = s then 1 else d u v
  have hdiff (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) :
      objective d x - objective (rep d) x = d s t - 1 := by
    have hterm (u v : V) :
        d u v * x u v - rep d u v * x u v =
          (if u = s then if v = t then d s t - 1 else 0 else 0) +
          (if u = t then if v = s then d s t - 1 else 0 else 0) := by
      dsimp only [rep]
      by_cases h1 : u = s ∧ v = t
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hst, he]
      · by_cases h2 : u = t ∧ v = s
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hst.symm, hx.symm u v, he, hd u v]
        · rw [if_neg (not_or.mpr ⟨h1, h2⟩), sub_self]
          split_ifs <;> simp_all
    unfold objective
    rw [← mul_sub, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib, hterm, sum_add_distrib]
    simp
    ring
  have hc' : ∀ u v, u ≠ v → 1 ≤ rep c u v := by
    intro u v huv
    dsimp only [rep]
    split_ifs
    · exact le_rfl
    · exact hc u v huv
  have hv' : objective (rep c) x = (Fintype.card V : ℝ) := by
    linarith [hdiff c hs]
  have hw' : ∀ u v, rep c u v = 1 → rep w u v ≤ 1 + p u + p v := by
    intro u v h1
    dsimp only [rep] at h1 ⊢
    split_ifs at h1 ⊢
    · linarith [hp u, hp v]
    · exact hub u v h1
  have hb := objective_support_gauge hx hc' hv' (rep w) p hw'
  linarith [hdiff w hw]

#print axioms path_support_gauge

end FractionalCuts
