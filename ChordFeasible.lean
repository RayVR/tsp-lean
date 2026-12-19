import ChordTable
import CutObjectives
import FourFeasible

/-!
# Subtour check for chord insertion

The table from `expand` at a fractional corner is a feasible subtour point.
Each vertex has degree two, and each nontrivial cut has weight two or more.
-/

namespace ChordLift

open Finset FractionalCuts CutObjectives

noncomputable section

private lemma Corner.expand_old {V : Type} [DecidableEq V] {m a b : V} {x : V → V → ℝ}
    (h : Corner m a b) (hs : ∀ u v, x u v = x v u) (ha : x m a = 1 / 2) (hb : x m b = 1 / 2)
    (u v : V) :
    expand m a b x (1 / 2) (1 / 2) 1 (.inl u) (.inl v) =
      x u v - (1 / 2) * edgeInd m a u v - (1 / 2) * edgeInd m b u v := by
  by_cases h1 : u = m ∧ v = a
  · rcases h1 with ⟨rfl, rfl⟩
    simp [expand, edgeInd, h.ma, h.ma.symm, h.ab, ha]
  by_cases h2 : u = a ∧ v = m
  · rcases h2 with ⟨rfl, rfl⟩
    simp [expand, edgeInd, h.ma, h.ma.symm, h.ab, hs u v, ha]
  by_cases h3 : u = m ∧ v = b
  · rcases h3 with ⟨rfl, rfl⟩
    simp [expand, edgeInd, h.mb, h.mb.symm, h.ab.symm, hb]
  by_cases h4 : u = b ∧ v = m
  · rcases h4 with ⟨rfl, rfl⟩
    simp [expand, edgeInd, h.mb, h.mb.symm, h.ab.symm, hs u v, hb]
  have hcond : ¬ ((u = m ∧ (v = a ∨ v = b)) ∨ (v = m ∧ (u = a ∨ u = b))) := by
    rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact h1 ⟨rfl, rfl⟩
    · exact h3 ⟨rfl, rfl⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact h4 ⟨rfl, rfl⟩
  simp [expand, edgeInd, hcond, h1, h2, h3, h4]

private lemma Corner.cutWeight_expand {V : Type} [Fintype V] [DecidableEq V]
    {m a b : V} {x : V → V → ℝ}
    (h : Corner m a b) (hx : SubtourFeasible x) (ha : x m a = 1 / 2) (hb : x m b = 1 / 2)
    (U : Finset (V ⊕ Bool)) :
    cutWeight (expand m a b x (1 / 2) (1 / 2) 1) U =
      cutWeight x (univ.filter fun v : V => Sum.inl v ∈ U) +
      (1 / 2) * (delta U (.inl m) (.inr false) + delta U (.inr false) (.inl a) -
        delta U (.inl m) (.inl a)) +
      (1 / 2) * (delta U (.inl m) (.inr true) + delta U (.inr true) (.inl b) -
        delta U (.inl m) (.inl b)) +
      delta U (.inr false) (.inr true) := by
  let y := expand m a b x (1 / 2) (1 / 2) 1
  let U₀ : Finset V := univ.filter fun v : V => Sum.inl v ∈ U
  have hy_symm : ∀ u v, y u v = y v u := expand_symm hx.symm
  have hdelta_old (u v : V) : delta U (.inl u) (.inl v) = delta U₀ u v := by
    simp [delta, U₀]
  have hsplit : (∑ u : V ⊕ Bool, ∑ v : V ⊕ Bool, delta U u v * y u v) =
      (∑ u : V, ∑ v : V, delta U (.inl u) (.inl v) * y (.inl u) (.inl v)) +
      (∑ u : V, ∑ d : Bool, delta U (.inl u) (.inr d) * y (.inl u) (.inr d)) +
      (∑ d : Bool, ∑ u : V, delta U (.inr d) (.inl u) * y (.inr d) (.inl u)) +
      (∑ d : Bool, ∑ e : Bool, delta U (.inr d) (.inr e) * y (.inr d) (.inr e)) := by
    simp only [Fintype.sum_sum_type, sum_add_distrib]
    ring
  have h1 : (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, delta U (.inl u) (.inl v) * y (.inl u) (.inl v)) =
      cutWeight x U₀ - (1 / 2) * delta U (.inl m) (.inl a) - (1 / 2) * delta U (.inl m) (.inl b) := by
    have hpt (u v : V) : delta U (.inl u) (.inl v) * y (.inl u) (.inl v) =
        delta U₀ u v * x u v -
        (1 / 2) * (delta U₀ u v * edgeInd m a u v) -
        (1 / 2) * (delta U₀ u v * edgeInd m b u v) := by
      dsimp only [y]
      rw [hdelta_old u v, h.expand_old hx.symm ha hb u v]
      ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum]
    have hxU : (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, delta U₀ u v * x u v) = cutWeight x U₀ := by
      simpa [objective] using objective_delta hx.symm U₀
    have hmaU : (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, delta U₀ u v * edgeInd m a u v) =
        delta U (.inl m) (.inl a) := by
      rw [hdelta_old m a]
      simpa [objective] using objective_edgeInd (delta_symm U₀) m a
    have hmbU : (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, delta U₀ u v * edgeInd m b u v) =
        delta U (.inl m) (.inl b) := by
      rw [hdelta_old m b]
      simpa [objective] using objective_edgeInd (delta_symm U₀) m b
    linarith
  have h23 : (∑ u : V, ∑ d : Bool, delta U (.inl u) (.inr d) * y (.inl u) (.inr d)) =
      ∑ d : Bool, ∑ u : V, delta U (.inr d) (.inl u) * y (.inr d) (.inl u) := by
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun u _ => ?_
    rw [delta_symm, hy_symm]
  have h3_false : (∑ u : V, delta U (.inr false) (.inl u) * y (.inr false) (.inl u)) =
      (1 / 2) * (delta U (.inl m) (.inr false) + delta U (.inr false) (.inl a)) := by
    have hpt (u : V) : delta U (.inr false) (.inl u) * y (.inr false) (.inl u) =
        (if u = m then delta U (.inr false) (.inl m) * (1 / 2) else 0) +
        (if u = a then delta U (.inr false) (.inl a) * (1 / 2) else 0) := by
      by_cases hum : u = m
      · subst hum
        simp [y, expand, h.ma]
      by_cases hua : u = a
      · subst hua
        simp [y, expand, h.ma.symm, ha]
      simp [y, expand, hum, hua]
    simp_rw [hpt, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [delta_symm U (.inr false) (.inl m)]
    ring
  have h3_true : (∑ u : V, delta U (.inr true) (.inl u) * y (.inr true) (.inl u)) =
      (1 / 2) * (delta U (.inl m) (.inr true) + delta U (.inr true) (.inl b)) := by
    have hpt (u : V) : delta U (.inr true) (.inl u) * y (.inr true) (.inl u) =
        (if u = m then delta U (.inr true) (.inl m) * (1 / 2) else 0) +
        (if u = b then delta U (.inr true) (.inl b) * (1 / 2) else 0) := by
      by_cases hum : u = m
      · subst hum
        simp [y, expand, h.mb]
      by_cases hub : u = b
      · subst hub
        simp [y, expand, h.mb.symm, hb]
      simp [y, expand, hum, hub]
    simp_rw [hpt, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [delta_symm U (.inr true) (.inl m)]
    ring
  have h3 : (∑ d : Bool, ∑ u : V, delta U (.inr d) (.inl u) * y (.inr d) (.inl u)) =
      (1 / 2) * (delta U (.inl m) (.inr false) + delta U (.inr false) (.inl a)) +
      (1 / 2) * (delta U (.inl m) (.inr true) + delta U (.inr true) (.inl b)) := by
    rw [Fintype.sum_bool, h3_true, h3_false]
    ring
  have h4 : (∑ d : Bool, ∑ e : Bool, delta U (.inr d) (.inr e) * y (.inr d) (.inr e)) =
      2 * delta U (.inr false) (.inr true) := by
    simp only [Fintype.sum_bool, y, expand, ite_true, ite_false, Bool.true_eq_false,
      Bool.false_eq_true, mul_zero, mul_one, zero_add, add_zero]
    rw [delta_symm U (.inr true) (.inr false)]
    ring
  change cutWeight y U = _
  rw [← objective_delta hy_symm U]
  unfold objective
  rw [hsplit, h23, h3, h4]
  linarith

/-- A unit chord at a corner with two half edges preserves subtour feasibility. -/
theorem Corner.feasible {V : Type} [Fintype V] [DecidableEq V] {m a b : V} {x : V → V → ℝ}
    (h : Corner m a b) (hx : SubtourFeasible x) (ha : x m a = 1 / 2) (hb : x m b = 1 / 2) :
    SubtourFeasible (expand m a b x (1 / 2) (1 / 2) 1) := by
  let y := expand m a b x (1 / 2) (1 / 2) 1
  have hy_symm : ∀ u v, y u v = y v u := expand_symm hx.symm
  have hy_diag : ∀ v, y v v = 0 := expand_zero hx.diag_zero
  refine ⟨hy_symm, hy_diag, ?_, ?_, ?_⟩
  · intro u v
    cases u <;> cases v <;> simp only [y, expand]
    · split_ifs
      · norm_num
      · exact hx.nonneg _ _
    · split_ifs <;> first | exact hx.nonneg _ _ | norm_num
    · split_ifs <;> first | exact hx.nonneg _ _ | norm_num
    · split_ifs <;> norm_num
  · apply TightChain.degree_eq_two_of_row_sum hy_diag
    intro v
    cases v with
    | inl u =>
      by_cases hu : u = m
      · subst hu
        have hc := h.row_center x (1 / 2) (1 / 2) 1
        have hr := hx.row_sum u
        dsimp only [y]
        linarith
      · rw [show (∑ w, y (.inl u) w) = ∑ w, x u w from h.row_other x (1 / 2) (1 / 2) 1 hu]
        exact hx.row_sum u
    | inr d =>
      rw [show (∑ w, y (.inr d) w) = x m (if d then b else a) + (if d then (1 / 2 : ℝ) else 1 / 2) + 1
        from h.row_tip x (1 / 2) (1 / 2) 1 d]
      cases d <;> simp [ha, hb] <;> norm_num
  · intro U hUne hUuniv
    let U₀ : Finset V := univ.filter fun v : V => Sum.inl v ∈ U
    rw [show cutWeight y U = _ from h.cutWeight_expand hx ha hb U]
    change 2 ≤ cutWeight x U₀ +
      (1 / 2) * (delta U (.inl m) (.inr false) + delta U (.inr false) (.inl a) -
        delta U (.inl m) (.inl a)) +
      (1 / 2) * (delta U (.inl m) (.inr true) + delta U (.inr true) (.inl b) -
        delta U (.inl m) (.inl b)) +
      delta U (.inr false) (.inr true)
    by_cases hU₀ne : U₀.Nonempty
    · by_cases hU₀univ : U₀ = univ
      · have hcut0 : cutWeight x U₀ = 0 := by
          simp [hU₀univ, cutWeight, crossWeight]
        have hall : ∀ v : V, Sum.inl v ∈ U := fun v => by
          have hv : v ∈ U₀ := by rw [hU₀univ]; exact mem_univ v
          exact (mem_filter.mp hv).2
        have hnotboth : ¬ (Sum.inr false ∈ U ∧ Sum.inr true ∈ U) := by
          rintro ⟨hp, hq⟩
          apply hUuniv
          ext z
          cases z with
          | inl v => simp [hall v]
          | inr d => cases d <;> simp [hp, hq]
        have hm := hall m
        have haU := hall a
        have hbU := hall b
        rw [hcut0]
        by_cases hp : Sum.inr false ∈ U <;> by_cases hq : Sum.inr true ∈ U
        · exact False.elim (hnotboth ⟨hp, hq⟩)
        · simp [delta, hm, haU, hbU, hp, hq]
          norm_num
        · simp [delta, hm, haU, hbU, hp, hq]
          norm_num
        · simp [delta, hm, haU, hbU, hp, hq]
          norm_num
      · have hsub := hx.subtour U₀ hU₀ne hU₀univ
        have htri1 := delta_triangle U (.inl m) (.inr false) (.inl a)
        have htri2 := delta_triangle U (.inl m) (.inr true) (.inl b)
        have hnonneg := delta_nonneg U (.inr false) (.inr true)
        linarith
    · rw [not_nonempty_iff_eq_empty] at hU₀ne
      have hcut0 : cutWeight x U₀ = 0 := by
        simp [hU₀ne, cutWeight, crossWeight]
      have hnone : ∀ v : V, Sum.inl v ∉ U := fun v hv => by
        have : v ∈ U₀ := mem_filter.mpr ⟨mem_univ v, hv⟩
        simp [hU₀ne] at this
      have hsome : Sum.inr false ∈ U ∨ Sum.inr true ∈ U := by
        obtain ⟨z, hz⟩ := hUne
        cases z with
        | inl v => exact False.elim (hnone v hz)
        | inr d => cases d <;> simp [hz]
      have hm := hnone m
      have haU := hnone a
      have hbU := hnone b
      rw [hcut0]
      by_cases hp : Sum.inr false ∈ U <;> by_cases hq : Sum.inr true ∈ U
      · simp [delta, hm, haU, hbU, hp, hq]
        norm_num
      · simp [delta, hm, haU, hbU, hp, hq]
        norm_num
      · simp [delta, hm, haU, hbU, hp, hq]
        norm_num
      · rcases hsome with h | h <;> contradiction

#print axioms Corner.feasible

end
end ChordLift
