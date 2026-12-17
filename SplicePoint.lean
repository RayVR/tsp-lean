import CutObjectives

/-!
# Spliced feasible points

The splice replaces the distinguished vertex of each point with the other
point. Cross edges use the product of the two distinguished edge weights.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

/-- Replace the distinguished vertices of two points with each other. -/
def splice {A B : Type} (x : Option A → Option A → ℝ)
    (y : Option B → Option B → ℝ) : A ⊕ B → A ⊕ B → ℝ
  | .inl a, .inl a' => x (some a) (some a')
  | .inr b, .inr b' => y (some b) (some b')
  | .inl a, .inr b => x (some a) none * y (some b) none / 2
  | .inr b, .inl a => x (some a) none * y (some b) none / 2

private theorem cutWeight_eq_sum {V : Type} [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (S : Finset V) :
    cutWeight f S = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then f u v else 0 := by
  unfold cutWeight crossWeight
  calc
    _ = ∑ u, if u ∈ S then ∑ v, if v ∉ S then f u v else 0 else 0 := by
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      apply sum_congr rfl
      intro u hu
      rw [← sum_filter]
      congr 1
      ext v
      simp
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      by_cases hU : u ∈ S <;> simp [hU]

private theorem sum_ite_and {V : Type} [Fintype V] (p : Prop) [Decidable p]
    (q : V → Prop) [DecidablePred q] (f : V → ℝ) :
    (∑ v, if p ∧ q v then f v else 0) = if p then ∑ v, if q v then f v else 0 else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem sum_ite_mul {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p]
    (f : V → ℝ) (c : ℝ) :
    (∑ v, if p v then f v * c else 0) = (∑ v, if p v then f v else 0) * c := by
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro v hv
  by_cases hp : p v <;> simp [hp]

private theorem sum_ite_mul_left {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p]
    (f : V → ℝ) (c : ℝ) :
    (∑ v, if p v then c * f v else 0) = c * (∑ v, if p v then f v else 0) := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v hv
  by_cases hp : p v <;> simp [hp]

private theorem splice_cut_formula {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (x : Option A → Option A → ℝ) (y : Option B → Option B → ℝ)
    (hxnone : ∑ a : A, x (some a) none = 2)
    (hynone : ∑ b : B, y (some b) none = 2) (S : Finset (A ⊕ B)) :
    cutWeight (splice x y) S =
      cutWeight x ((univ.filter fun a => Sum.inl a ∈ S).image some) +
      cutWeight y ((univ.filter fun b => Sum.inr b ∈ S).image some) -
      (∑ a, if Sum.inl a ∈ S then x (some a) none else 0) *
        (∑ b, if Sum.inr b ∈ S then y (some b) none else 0) := by
  classical
  let alpha : ℝ := ∑ a, if Sum.inl a ∈ S then x (some a) none else 0
  let alphac : ℝ := ∑ a, if Sum.inl a ∉ S then x (some a) none else 0
  let beta : ℝ := ∑ b, if Sum.inr b ∈ S then y (some b) none else 0
  let betac : ℝ := ∑ b, if Sum.inr b ∉ S then y (some b) none else 0
  have halpha : alpha + alphac = 2 := by
    rw [← hxnone]
    dsimp [alpha, alphac]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    by_cases hSa : Sum.inl a ∈ S <;> simp [hSa]
  have hbeta : beta + betac = 2 := by
    rw [← hynone]
    dsimp [beta, betac]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    by_cases hSb : Sum.inr b ∈ S <;> simp [hSb]
  have halphac : (∑ a, if Sum.inl a ∉ S then x (some a) none else 0) =
      2 - (∑ a, if Sum.inl a ∈ S then x (some a) none else 0) := by
    dsimp [alpha, alphac] at halpha
    linarith
  have hbetac : (∑ b, if Sum.inr b ∉ S then y (some b) none else 0) =
      2 - (∑ b, if Sum.inr b ∈ S then y (some b) none else 0) := by
    dsimp [beta, betac] at hbeta
    linarith
  have hcrossL :
      (∑ a, if Sum.inl a ∈ S then x (some a) none * betac * (1 / 2) else 0) =
        alpha * betac / 2 := by
    calc
      _ = ∑ a, if Sum.inl a ∈ S then x (some a) none * (betac / 2) else 0 := by
        apply sum_congr rfl
        intro a ha
        by_cases hSa : Sum.inl a ∈ S
        · simp [hSa]
          ring
        · simp [hSa]
      _ = _ := by rw [sum_ite_mul]; ring
  have hcrossR :
      (∑ b, if Sum.inr b ∈ S then alphac * y (some b) none * (1 / 2) else 0) =
        beta * alphac / 2 := by
    calc
      _ = ∑ b, if Sum.inr b ∈ S then y (some b) none * (alphac / 2) else 0 := by
        apply sum_congr rfl
        intro b hb
        by_cases hSb : Sum.inr b ∈ S
        · simp [hSb]
          ring
        · simp [hSb]
      _ = _ := by rw [sum_ite_mul]; ring
  rw [cutWeight_eq_sum, cutWeight_eq_sum, cutWeight_eq_sum]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [splice, mem_image, Option.some.injEq, Option.some_ne_none,
    exists_eq_right, mem_filter, mem_univ, true_and]
  simp only [and_false, exists_false, false_and, if_false, not_false_eq_true,
    true_and, and_true]
  simp_rw [sum_ite_and]
  simp_rw [div_eq_mul_inv]
  simp_rw [sum_ite_mul, sum_ite_mul_left]
  simp_rw [Finset.sum_add_distrib]
  dsimp [alphac, betac] at hcrossL hcrossR
  simp only [one_div] at hcrossL hcrossR
  rw [hcrossL, hcrossR]
  dsimp [alpha, beta, alphac, betac] at halpha hbeta ⊢
  rw [halphac, hbetac]
  simp
  ring

/-- The splice of two feasible points is feasible. -/
theorem splice_feasible {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}
    (hx : SubtourFeasible x) (hy : SubtourFeasible y) :
    SubtourFeasible (splice x y) := by
  classical
  have hxnone : ∑ a : A, x (some a) none = 2 := by
    have hrow := hx.row_sum none
    rw [Fintype.sum_option, hx.diag_zero] at hrow
    simpa [hx.symm] using hrow
  have hynone : ∑ b : B, y (some b) none = 2 := by
    have hrow := hy.row_sum none
    rw [Fintype.sum_option, hy.diag_zero] at hrow
    simpa [hy.symm] using hrow
  have hrow : ∀ u : A ⊕ B, ∑ v, splice x y u v = 2 := by
    rintro (a | b)
    · rw [Fintype.sum_sum_type]
      have ha := hx.row_sum (some a)
      rw [Fintype.sum_option] at ha
      simp only [splice]
      have heq : ∑ b : B, x (some a) none * y (some b) none / 2 = x (some a) none := by
        calc
          _ = x (some a) none * (∑ b : B, y (some b) none) / 2 := by
            ring_nf
            rw [Finset.mul_sum]
            rw [Finset.sum_mul]
          _ = _ := by rw [hynone]; ring
      rw [heq]
      linarith
    · rw [Fintype.sum_sum_type]
      have hb := hy.row_sum (some b)
      rw [Fintype.sum_option] at hb
      simp only [splice]
      have heq : ∑ a : A, x (some a) none * y (some b) none / 2 =
          (∑ a : A, x (some a) none) * y (some b) none / 2 := by
        rw [Finset.sum_mul, Finset.sum_div]
      rw [heq, hxnone]
      linarith
  have hsym (u v : A ⊕ B) : splice x y u v = splice x y v u := by
    cases u <;> cases v <;> simp [splice, hx.symm, hy.symm, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hsym
  · rintro (a | b) <;> simp [splice, hx.diag_zero, hy.diag_zero]
  · rintro (a | b) (a' | b') <;> simp only [splice]
    · exact hx.nonneg _ _
    · exact div_nonneg (mul_nonneg (hx.nonneg _ _) (hy.nonneg _ _)) (by norm_num)
    · exact div_nonneg (mul_nonneg (hx.nonneg _ _) (hy.nonneg _ _)) (by norm_num)
    · exact hy.nonneg _ _
  · intro u
    rw [degree, cutWeight, crossWeight, sum_singleton]
    have hc : ({u} : Finset (A ⊕ B))ᶜ = univ.erase u := by
      ext v
      simp [eq_comm]
    rw [hc]
    have hu := hrow u
    rw [← add_sum_erase univ (splice x y u) (mem_univ u)] at hu
    rw [show splice x y u u = 0 by cases u <;> simp [splice, hx.diag_zero, hy.diag_zero], zero_add] at hu
    exact hu
  · intro S hS hproper
    let alpha : ℝ := ∑ a, if Sum.inl a ∈ S then x (some a) none else 0
    let alphac : ℝ := ∑ a, if Sum.inl a ∉ S then x (some a) none else 0
    let beta : ℝ := ∑ b, if Sum.inr b ∈ S then y (some b) none else 0
    let betac : ℝ := ∑ b, if Sum.inr b ∉ S then y (some b) none else 0
    have halpha : alpha + alphac = 2 := by
      rw [← hxnone]
      dsimp [alpha, alphac]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      by_cases hSa : Sum.inl a ∈ S <;> simp [hSa]
    have hbeta : beta + betac = 2 := by
      rw [← hynone]
      dsimp [beta, betac]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro b hb
      by_cases hSb : Sum.inr b ∈ S <;> simp [hSb]
    have lower (T : Finset (A ⊕ B)) (hT : T.Nonempty)
        (hprod : (∑ a, if Sum.inl a ∈ T then x (some a) none else 0) *
          (∑ b, if Sum.inr b ∈ T then y (some b) none else 0) ≤ 2) :
        2 ≤ cutWeight (splice x y) T := by
      let LT : Finset A := univ.filter fun a => Sum.inl a ∈ T
      let RT : Finset B := univ.filter fun b => Sum.inr b ∈ T
      let PT : Finset (Option A) := LT.image some
      let QT : Finset (Option B) := RT.image some
      let aT : ℝ := ∑ a, if Sum.inl a ∈ T then x (some a) none else 0
      let bT : ℝ := ∑ b, if Sum.inr b ∈ T then y (some b) none else 0
      have hf : cutWeight (splice x y) T =
          cutWeight x PT + cutWeight y QT - aT * bT := by
        simpa [PT, QT, LT, RT, aT, bT] using splice_cut_formula x y hxnone hynone T
      have hPT (hN : PT.Nonempty) : 2 ≤ cutWeight x PT := by
        apply hx.subtour PT hN
        intro heq
        have hn : none ∈ PT := heq.symm ▸ mem_univ none
        simp [PT] at hn
      have hQT (hN : QT.Nonempty) : 2 ≤ cutWeight y QT := by
        apply hy.subtour QT hN
        intro heq
        have hn : none ∈ QT := heq.symm ▸ mem_univ none
        simp [QT] at hn
      have ha_zero (hn : ¬ PT.Nonempty) : aT = 0 := by
        dsimp [aT]
        apply sum_eq_zero
        intro a ha
        by_cases hTa : Sum.inl a ∈ T
        · exfalso
          apply hn
          exact ⟨some a, by simp [PT, LT, hTa]⟩
        · simp [hTa]
      have hb_zero (hn : ¬ QT.Nonempty) : bT = 0 := by
        dsimp [bT]
        apply sum_eq_zero
        intro b hb
        by_cases hTb : Sum.inr b ∈ T
        · exfalso
          apply hn
          exact ⟨some b, by simp [QT, RT, hTb]⟩
        · simp [hTb]
      by_cases hpn : PT.Nonempty
      · by_cases hqn : QT.Nonempty
        · linarith [hPT hpn, hQT hqn]
        · have hqe := Finset.not_nonempty_iff_eq_empty.mp hqn
          rw [hqe] at hf
          simp [cutWeight, crossWeight, hb_zero hqn] at hf
          change 2 ≤ ∑ u ∈ T, ∑ v ∈ Tᶜ, splice x y u v
          rw [hf]
          exact hPT hpn
      · have hqn : QT.Nonempty := by
          obtain ⟨u, hu⟩ := hT
          cases u with
          | inl a =>
              exfalso
              apply hpn
              exact ⟨some a, by simp [PT, LT, hu]⟩
          | inr b => exact ⟨some b, by simp [QT, RT, hu]⟩
        have hpe := Finset.not_nonempty_iff_eq_empty.mp hpn
        rw [hpe] at hf
        simp [cutWeight, crossWeight, ha_zero hpn] at hf
        change 2 ≤ ∑ u ∈ T, ∑ v ∈ Tᶜ, splice x y u v
        rw [hf]
        exact hQT hqn
    have ha : 0 ≤ alpha := by
      dsimp [alpha]
      exact sum_nonneg fun a _ => by split <;> simp_all [hx.nonneg]
    have hac : 0 ≤ alphac := by
      dsimp [alphac]
      exact sum_nonneg fun a _ => by split <;> simp_all [hx.nonneg]
    have hb : 0 ≤ beta := by
      dsimp [beta]
      exact sum_nonneg fun b _ => by split <;> simp_all [hy.nonneg]
    have hbc : 0 ≤ betac := by
      dsimp [betac]
      exact sum_nonneg fun b _ => by split <;> simp_all [hy.nonneg]
    by_cases hp : alpha * beta ≤ 2
    · exact lower S hS (by simpa [alpha, beta] using hp)
    · have ha_le : alpha ≤ 2 := by linarith
      have hb_le : beta ≤ 2 := by linarith
      have ha_one : 1 < alpha := by
        apply lt_of_not_ge
        intro hle
        exact hp (by simpa using mul_le_mul hle hb_le hb (by norm_num))
      have hb_one : 1 < beta := by
        apply lt_of_not_ge
        intro hle
        exact hp (by simpa using mul_le_mul ha_le hle hb (by norm_num))
      have hprod : alphac * betac ≤ 2 := by
        have hac_one : alphac ≤ 1 := by linarith
        have hbc_one : betac ≤ 1 := by linarith
        exact (mul_le_one₀ hac_one hbc hbc_one).trans (by norm_num)
      have hc := lower Sᶜ (by
        rw [nonempty_iff_ne_empty]
        intro he
        apply hproper
        rw [← compl_compl S, he, compl_empty]) (by
          simpa [alphac, betac] using hprod)
      rw [cutWeight_compl hsym] at hc
      exact hc

#print axioms splice_feasible

end

end HalfCuts
