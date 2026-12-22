import FixedLift.Separation

/-!
# A specified ratio at a unique optimum

An equal increase of all off-diagonal costs preserves all objective differences.
It gives each smaller ratio above one at the same optimum.
-/

namespace FundamentalMatch
open Finset FractionalCuts CutObjectives PairMeanCost TourHull

noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- An equal increase on all edges gives the specified ratio at the same unique optimum. -/
theorem StrictOptimum.realize {c x : V → V → ℝ} (h : StrictOptimum c x)
    {ρ : ℝ} (hρ : 1 < ρ) (r : V) (hne : (points r).Nonempty)
    (hgap : ∀ z ∈ points r, ρ * objective c x < objective c z) :
    ∃ p : V → V → ℝ, StrictOptimum p x ∧ 0 < objective p x ∧
      (∀ z ∈ points r, ρ * objective p x ≤ objective p z) ∧
      ∃ z ∈ points r, ρ * objective p x = objective p z := by
  obtain ⟨t,ht,hmin⟩ := Set.exists_min_image _ (objective c) (points_finite r) hne
  have hpos := sub_pos.mpr (hgap t ht)
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    letI : Nonempty V := ⟨r⟩
    dsimp only [n]
    exact_mod_cast Fintype.card_pos (α := V)
  let a := (objective c t - ρ * objective c x) / ((ρ-1)*n)
  have ha : 0 < a := div_pos hpos (mul_pos (sub_pos.mpr hρ) hn)
  let p : V → V → ℝ := fun i j ↦ if i = j then 0 else c i j + a
  have he (z : V → V → ℝ) (hz : SubtourFeasible z) :
      objective p z = objective c z + a*n := by
    have hp' : objective p z = objective (fun i j ↦ c i j + a) z := by
      unfold objective
      congr 1
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst j
        simp [hz.diag_zero]
      · simp [p,hij]
    have hconst : objective (fun _ _ : V ↦ a) z = a * n := by
      unfold objective
      simp_rw [← mul_sum,hz.row_sum]
      simp [n]
      ring
    rw [hp', objective_add, hconst]
  have hnn (i j : V) : 0 ≤ c i j := by
    by_cases hij : i = j
    · simp [hij,h.diag]
    · exact (h.pos i j hij).le
  have hstrict : StrictOptimum p x := by
    refine ⟨fun i ↦ by simp [p], ?_, ?_, ?_, ⟨h.optimum.1,?_⟩, ?_⟩
    · intro i j
      simp only [p,h.symm i j,eq_comm (a := i)]
    · intro i j hij
      simpa [p,hij] using add_pos (h.pos i j hij) ha
    · intro i j k hij hjk
      simp only [p, if_neg hij, if_neg hjk]
      split_ifs <;> linarith [h.strict _ _ _ hij hjk, hnn i j, hnn j k]
    · intro z hz
      rw [he _ h.optimum.1, he _ hz]
      exact add_le_add_right (h.optimum.2 z hz) _
    · intro z hz hcost
      rw [he _ hz, he _ h.optimum.1] at hcost
      exact h.unique z hz (add_right_cancel hcost)
  have htie : ρ * objective p x = objective p t := by
    rw [he _ h.optimum.1,he _ ht.1]
    have haeq : a * ((ρ - 1)*n) = objective c t - ρ * objective c x :=
      div_mul_cancel₀ _ (mul_pos (sub_pos.mpr hρ) hn).ne'
    linarith
  refine ⟨p,hstrict,?_,?_,t,ht,htie⟩
  · rw [he _ h.optimum.1]
    have hx : 0 ≤ objective c x := by
      unfold objective
      exact mul_nonneg (by norm_num)
        (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (h.optimum.1.nonneg i j))
    exact add_pos_of_nonneg_of_pos hx (mul_pos ha hn)
  · intro z hz
    rw [htie,he _ ht.1,he _ hz.1]
    exact add_le_add_right (hmin z hz) _

end
end FundamentalMatch
