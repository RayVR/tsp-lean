import TurnWeights

/-!
# Neighbors on tight metric turns

A positive used edge leads to a positive edge of the initial point. The new
edge stays on the same metric geodesic.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V]

/-- A positive used edge has a positive initial edge on the same geodesic. -/
theorem tight_neighbor_of_used
    {x c : V → V → ℝ} {ρ : ℝ} {T : V → V → V → ℝ}
    (hx : ∀ a b, 0 ≤ x a b)
    (hc0 : ∀ a, c a a = 0)
    (hcs : ∀ a b, c a b = c b a)
    (hcp : ∀ a b, a ≠ b → 0 < c a b)
    (hct : ∀ a b e, c a e ≤ c a b + c b e)
    (hTn : ∀ v a b, 0 ≤ T v a b)
    (hTr : ∀ v a b, v = a ∨ v = b ∨ a = b → T v a b = 0)
    (hTt : ∀ v a b, 0 < T v a b → c v a + c v b = c a b)
    (hres : ∀ a b, 0 ≤ residual (fun i j ↦ ρ * x i j) T a b)
    {v a : V} (hua : 0 < used T v a) :
    ∃ i, i ≠ v ∧ 0 < x v i ∧ c v i + c i a = c v a := by
  classical
  let candidates : Finset V := univ.filter fun i ↦
    0 < used T v i + used T i v ∧ c v i + c i a = c v a
  have ha_mem : a ∈ candidates := by
    simp only [candidates, mem_filter, mem_univ, true_and]
    constructor
    · have hused_nonneg : 0 ≤ used T a v := used_nonneg hTn a v
      linarith
    · rw [hc0]
      ring
  obtain ⟨i, hi_mem, hi_min⟩ := exists_min_image candidates (fun j ↦ c v j)
    ⟨a, ha_mem⟩
  have hi := (mem_filter.mp hi_mem).2
  have hiv : i ≠ v := by
    intro h
    subst i
    have huvv : used T v v = 0 := by
      unfold used
      apply sum_eq_zero
      intro b _
      exact hTr v v b (Or.inl rfl)
    rw [huvv] at hi
    linarith
  refine ⟨i, hiv, ?_, hi.2⟩
  by_contra hxi
  have hxi0 : x v i = 0 := le_antisymm (le_of_not_gt hxi) (hx v i)
  have hjpos : 0 < joined T v i := by
    have hr := hres v i
    simp only [residual, hxi0, mul_zero, zero_sub] at hr
    linarith
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hjpos.ne'
  have hjT := (hTn j v i).lt_of_ne hj.symm
  have hji : j ≠ i := by
    intro h
    have := hTr j v i (Or.inr (Or.inl h))
    linarith
  have hjtight : c v j + c j i = c v i := by
    have h := hTt j v i hjT
    rw [hcs j v] at h
    exact h
  have hj_demand : 0 < used T v j + used T j v :=
    add_pos_of_nonneg_of_pos (used_nonneg hTn v j)
      (hjT.trans_le (single_le_sum (fun b _ ↦ hTn j v b) (mem_univ i)))
  have hjgeo : c v j + c j a = c v a := by
    have hja := hct j i a
    have hva := hct v j a
    linarith [hi.2, hjtight]
  have hj_mem : j ∈ candidates := by
    simp only [candidates, mem_filter, mem_univ, true_and]
    exact ⟨hj_demand, hjgeo⟩
  have hmin := hi_min j hj_mem
  have hjipos := hcp j i hji
  linarith

#print axioms tight_neighbor_of_used

end

end FractionalCuts
