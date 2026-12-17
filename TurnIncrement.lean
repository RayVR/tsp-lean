import TurnResidual

/-!
# Increase one pair of positive residual edges

Each of the two capacities has positive slack. Only finitely many cuts can limit
the increase, and each such cut has positive slack.
-/

namespace FractionalCuts
open Finset Filter Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {R : Finset V} {T : V → V → V → ℝ}

theorem sum_edgeInd (p q j : V) :
    (∑ k, edgeInd p q j k) =
      (if j = p then (1 : ℝ) else 0) + if j = q then 1 else 0 := by
  by_cases hjp : j = p <;> by_cases hjq : j = q <;> by_cases hpq : p = q <;>
    simp [edgeInd, hjp, hjq, hpq, eq_comm, sum_add_distrib]

private def increase (T : V → V → V → ℝ) (v a b : V) (t : ℝ) (i j k : V) :=
  T i j k + if i = v then t * edgeInd a b j k else 0

private theorem increase_used (v a b : V) (t : ℝ) (i j : V) :
    used (increase T v a b t) i j = used T i j +
      if i = v then t * ((if j = a then 1 else 0) + if j = b then 1 else 0) else 0 := by
  by_cases h : i = v
  · simp only [used,increase,if_pos h,sum_add_distrib,← mul_sum]
    rw [sum_edgeInd]
  · simp [used,increase,h]

private theorem increase_loss (v a b : V) (t : ℝ) (S : Finset V) :
    loss (increase T v a b t) S = loss T S + 2*t*turn S v a b := by
  have he (i j : V) :
      (∑ k, turn S i j k * edgeInd a b j k) =
        (if j = a then turn S i j b else 0) + if j = b then turn S i j a else 0 := by
    by_cases h₁ : j = a <;> by_cases h₂ : j = b <;> by_cases h₃ : a = b <;>
      simp [edgeInd,mul_add,sum_add_distrib,h₁,h₂,h₃,eq_comm (a:=b) (b:=a)]
  have he' (i : V) :
      (∑ j, ∑ k, turn S i j k * if i = v then t * edgeInd a b j k else 0) =
        if i = v then 2*t*turn S v a b else 0 := by
    by_cases hi : i = v
    · subst i
      simp only [if_true,mul_left_comm (turn S v _ _) t,← mul_sum,he,sum_add_distrib,
        sum_ite_eq',mem_univ]
      rw [turn_symm S v b a]
      ring
    · simp [hi]
  simp only [loss,increase,mul_add,sum_add_distrib,he',sum_ite_eq',mem_univ,if_true]

/-- A pair that avoids the tight cuts permits a strict increase. -/
theorem PartialTurns.improve (h : PartialTurns x R T) (v a b : V) (hv : v ∉ R)
    (hab : a ≠ b) (ha : used T v a < x v a) (hb : used T v b < x v b)
    (hstrict : ∀ S, ProtectedCut R S → turn S v a b ≠ 0 →
      loss T S < cutWeight x S - 2) :
    ∃ U, PartialTurns x R U ∧ (∑ i, ∑ j, used T i j) < ∑ i, ∑ j, used U i j := by
  have hcuts : ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset V, ProtectedCut R S →
      loss (increase T v a b t) S ≤ cutWeight x S - 2 := by
    rw [Filter.eventually_all]
    intro S
    by_cases hp : ProtectedCut R S
    · by_cases hturn : turn S v a b = 0
      · exact Eventually.of_forall fun t _ => by
          rw [increase_loss,hturn,mul_zero,add_zero]
          exact h.cuts _ hp
      have hcont : ContinuousAt (fun t : ℝ => loss T S + 2*t*turn S v a b) 0 := by fun_prop
      have he : ∀ᶠ t : ℝ in 𝓝 0, loss T S + 2*t*turn S v a b < cutWeight x S - 2 :=
        hcont.eventually (eventually_lt_nhds (by simpa using hstrict S hp hturn))
      exact he.mono fun t ht _ => by rw [increase_loss]; exact ht.le
    · exact Eventually.of_forall fun _ hp' => (hp hp').elim
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < x v a - used T v a ∧
      t < x v b - used T v b ∧
      ∀ S : Finset V, ProtectedCut R S → loss (increase T v a b t) S ≤ cutWeight x S - 2 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (sub_pos.mpr ha)).filter_mono
      nhdsWithin_le_nhds, (eventually_lt_nhds (sub_pos.mpr hb)).filter_mono
      nhdsWithin_le_nhds,hcuts.filter_mono nhdsWithin_le_nhds] with t ht ha' hb' hc
    exact ⟨ht,ha',hb',hc⟩
  obtain ⟨t,ht,hta,htb,hc⟩ := he.exists
  refine ⟨increase T v a b t,⟨?_,?_,?_,?_,hc⟩,?_⟩
  · intro i j k
    refine add_nonneg (h.nonneg _ _ _) ?_
    split
    · exact mul_nonneg ht.le (edgeInd_nonneg _ _ _ _)
    · exact le_rfl
  · intro i j k
    rw [increase,increase,h.symm i j k,edgeInd_symm a b j k]
  · intro i j
    simp [increase,h.diag,edgeInd_diag_zero hab]
  · intro i j
    by_cases hi : i = v
    · subst i
      rw [increase_used,if_pos rfl,if_neg hv]
      by_cases hj : j = a
      · subst j
        simp [hab]
        linarith
      by_cases hj' : j = b
      · subst j
        simp [hab.symm]
        linarith
      simpa [hj,hj',hv] using h.cap v j
    · simpa [increase_used,hi] using h.cap i j
  · apply sum_lt_sum
    · intro i _
      apply sum_le_sum
      intro j _
      rw [increase_used]
      apply le_add_of_nonneg_right
      split_ifs <;> positivity
    · refine ⟨v,mem_univ v,?_⟩
      simp only [increase_used,if_true,sum_add_distrib, ← mul_sum, sum_ite_eq',mem_univ]
      linarith

#print axioms PartialTurns.improve
end
end FractionalCuts
