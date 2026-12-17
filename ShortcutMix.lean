import FullTurns
import ShortcutCost

/-!
# A convex combination of a subtour point and its shortcuts

For a weight r from zero to one third, the new point satisfies the degree equations.
Each cut with two large sides has a minimum weight of `2 * (1 + r)`.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {T : V → V → V → ℝ}

/-- Replace a fraction of the point by the shortcuts. -/
def mix (x : V → V → ℝ) (T : V → V → V → ℝ) (r : ℝ) (a b : V) : ℝ :=
  (1-r) * x a b + r * joined T a b

namespace FullTurns

variable (h : FullTurns x T) (hx : SubtourFeasible x)
include h hx

theorem mix_cut (r : ℝ) (S : Finset V) :
    cutWeight (mix x T r) S = (1+r) * cutWeight x S - r * loss T S := by
  rw [loss_identity h.symm,show used T = x from funext fun a => funext (h.rows a),
    objective_delta hx.symm]
  have hlin : cutWeight (mix x T r) S =
      (1-r) * cutWeight x S + r * cutWeight (joined T) S := by
    simp only [mix,cutWeight,crossWeight,sum_add_distrib,mul_sum]
  rw [hlin]
  ring

theorem mix_large {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/3) (S : Finset V)
    (ha : 2 ≤ S.card) (hb : 2 ≤ Sᶜ.card) :
    2 * (1+r) ≤ cutWeight (mix x T r) S := by
  rw [h.mix_cut hx]
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hproper : S ≠ univ := fun he => by simp [he] at hb
  have hl := mul_le_mul_of_nonneg_left (h.cuts S ha hb) hr
  have hs := mul_nonneg (show 0 ≤ 1-3*r by linarith) (sub_nonneg.mpr (hx.subtour S hne hproper))
  linarith

theorem mix_feasible {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    SubtourFeasible (mix x T r) := by
  have hs (a b : V) : mix x T r a b = mix x T r b a := by
    rw [mix,mix,hx.symm a b,joined_symm h.symm a b]
  have hd (a : V) : mix x T r a a = 0 := by simp [mix,joined,h.diag,hx.diag_zero]
  have hdeg (a : V) : degree (mix x T r) a = 2 := by
    have he : degree (mix x T r) a = ∑ b, mix x T r a b := by
      simp only [degree,cutWeight,crossWeight,sum_singleton]
      rw [← add_sum_erase univ (fun b => mix x T r a b) (mem_univ a),hd,zero_add]
      congr 1
      ext b
      simp [eq_comm]
    rw [he]
    simp only [mix,sum_add_distrib,← mul_sum,hx.row_sum,shortcut_rows hx h.rows]
    ring
  refine ⟨hs,hd,?_,hdeg,?_⟩
  · intro a b
    exact add_nonneg (mul_nonneg (by linarith) (hx.nonneg _ _))
      (mul_nonneg hr (sum_nonneg fun v _ => h.nonneg v a b))
  · intro S ha hb
    have hsmall (A : Finset V) (hc : A.Nonempty) (hlt : ¬ 2 ≤ A.card) :
        2 ≤ cutWeight (mix x T r) A := by
      obtain ⟨a,rfl⟩ := card_eq_one.mp (show A.card = 1 from by
        have := card_pos.mpr hc
        omega)
      exact (hdeg a).ge
    by_cases hc : 2 ≤ S.card
    · by_cases he : 2 ≤ Sᶜ.card
      · exact le_trans (by linarith) (h.mix_large hx hr hr' S hc he)
      · rw [← cutWeight_compl hs]
        exact hsmall _ (nonempty_iff_ne_empty.mpr (by simpa using hb)) he
    exact hsmall _ ha hc

omit hx in
theorem mix_cost {r : ℝ} (hr : 0 ≤ r) (c : V → V → ℝ)
    (hs : ∀ a b, c a b = c b a) (ht : ∀ a b d, c a d ≤ c a b + c b d) :
    objective c (mix x T r) ≤ (1+r) * objective c x := by
  have he : objective c (mix x T r) = (1-r)*objective c x + r*objective c (joined T) := by
    simp only [objective,mix,mul_add,mul_left_comm (c _ _) (1-r),
      mul_left_comm (c _ _) r,← mul_sum,sum_add_distrib]
    ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (shortcut_cost h.nonneg h.symm h.rows c hs ht) hr]

end FullTurns

#print axioms FullTurns.mix_large
#print axioms FullTurns.mix_feasible
#print axioms FullTurns.mix_cost
end
end FractionalCuts
