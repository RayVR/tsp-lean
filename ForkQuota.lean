import ForkTests

/-!
# Remove the scalar from a comparison test

Give each of the three rows its own choice of a permitted split.
The two repeated positions can then use different splits. At a fixed
coefficient, repetition of the cheaper row restores the required form.

With independent choices in the three positions, a single coefficient
enforces the required number of differences without a loss.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

/-- With three independent choices, a price on the count gives an exact
test. Nonnegative prices require at least two successes. All real prices
require exactly two. -/
private theorem three_choices {A : Type} [Fintype A] (B : Fin 3 → A → Prop)
    (c d : A → ℝ) (hd : ∀ a, d a = 0 ∨ d a = 1) (P : Prop)
    (h : ∀ l : ℝ, 0 ≤ l ∨ P → ∃ x : Fin 3 → A, (∀ i, B i (x i)) ∧
      (∑ i, (c (x i) + l * (2 - 3 * d (x i)))) ≤ 0) :
    ∃ x : Fin 3 → A, (∀ i, B i (x i)) ∧ 2 ≤ (∑ i, d (x i)) ∧
      (P → (∑ i, d (x i)) = 2) ∧ (∑ i, c (x i)) ≤ 0 := by
  classical
  let C (x : Fin 3 → A) := ∑ i, c (x i)
  let D (x : Fin 3 → A) := ∑ i, d (x i)
  let F := univ.filter fun x : Fin 3 → A => ∀ i, B i (x i)
  have hF (x) : x ∈ F ↔ ∀ i, B i (x i) := by simp [F]
  have fee (l : ℝ) (hl : 0 ≤ l ∨ P) : ∃ x ∈ F, C x + 3*l*(2-D x) ≤ 0 := by
    obtain ⟨x,hx,hle⟩ := h l hl
    refine ⟨x,(hF x).mpr hx,?_⟩
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hle
    unfold C D
    linarith only [hle]
  obtain ⟨x,hx,_⟩ := fee 0 (.inl le_rfl)
  obtain ⟨z,_,hz⟩ := exists_min_image F C ⟨x,hx⟩
  let L := |C z| + 1
  have hL : 0 < L := by unfold L; positivity
  have hmin (x) (hx : x ∈ F) : -L < C x := by
    unfold L
    linarith only [neg_le_abs (C z),hz x hx]
  have hcount (x) : D x ≤ 1 ∨ D x = 2 ∨ ∀ i, d (x i) = 1 := by
    unfold D
    rw [Fin.sum_univ_three]
    rcases hd (x 0) with h₀|h₀ <;> rcases hd (x 1) with h₁|h₁ <;>
      rcases hd (x 2) with h₂|h₂ <;> norm_num [h₀,h₁,h₂]
    intro i
    fin_cases i <;> assumption
  obtain ⟨y,hy,hyle⟩ := fee L (.inl hL.le)
  rcases hcount y with hd1|hd2|hd3
  · have hh := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2 - D y by linarith) hL.le
    linarith only [hh,hmin y hy,hL,hyle]
  · exact ⟨y,(hF y).mp hy,hd2.ge,fun _ => hd2,by simpa [hd2,C] using hyle⟩
  let U := F.filter fun x => ∀ i, d (x i) = 1
  obtain ⟨Y,hY,hbest⟩ := exists_min_image U C ⟨y,mem_filter.mpr ⟨hy,hd3⟩⟩
  obtain ⟨hYF,hDY⟩ := mem_filter.mp hY
  have hdY : D Y = 3 := by simp [D,hDY]
  let X (x : Fin 3 → A) (i : Fin 3) (j : Fin 3) := if j = i then x j else Y j
  have hX (x) (hx : x ∈ F) (i) : X x i ∈ F := by
    apply (hF _).mpr
    intro j
    unfold X
    split
    · exact (hF _).mp hx j
    exact (hF _).mp hYF j
  have hsum (x : Fin 3 → A) (i : Fin 3) (b : A → ℝ) :
      (∑ j, b (X x i j)) + b (Y i) = (∑ j, b (Y j)) + b (x i) := by
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => b (Y j)) (mem_univ i)]
    rw [sum_congr rfl (show ∀ j ∈ univ.erase i, b (X x i j) = b (Y j) from
      fun j hj => by simp [X,(mem_erase.mp hj).1])]
    rw [show X x i i = x i from if_pos rfl,add_right_comm]
  let R := F.filter fun x => 2 ≤ D x ∧ (P → D x = 2)
  have hR : R.Nonempty := by
    by_cases hs : P
    · obtain ⟨x,hx,hfee⟩ := fee (-L) (.inr hs)
      obtain ⟨i,hdi⟩ : ∃ i, d (x i) = 0 := by
        by_contra hn
        have hd' (i) := (hd (x i)).resolve_left (fun h => hn ⟨i,h⟩)
        rw [show D x = 3 by simp [D,hd']] at hfee
        linarith only [hfee,hmin x hx,hL]
      have he : D (X x i) = 2 := by
        have hh : D (X x i) + d (Y i) = D Y + d (x i) := hsum _ _ d
        linarith only [hh,hDY i,hdY,hdi]
      exact ⟨_,mem_filter.mpr ⟨hX x hx i,he.ge,fun _ => he⟩⟩
    exact ⟨Y,mem_filter.mpr ⟨hYF,by rw [hdY]; norm_num,fun h => (hs h).elim⟩⟩
  obtain ⟨Z,hZ,hopt⟩ := exists_min_image R C hR
  obtain ⟨hz,h2,hP⟩ := mem_filter.mp hZ
  refine ⟨Z,(hF _).mp hz,h2,hP,?_⟩
  let l := (C Y - C Z)/3
  have hl : 0 ≤ l ∨ P := by
    apply or_iff_not_imp_right.mpr
    intro hn
    have hy : Y ∈ R := mem_filter.mpr ⟨hYF,by rw [hdY]; norm_num,fun h => (hn h).elim⟩
    exact div_nonneg (sub_nonneg.mpr (hopt Y hy)) (by norm_num)
  obtain ⟨x,hx,hfee⟩ := fee l hl
  have hrow (i) : c (Y i) ≤ c (x i) + 3 * l * (1 - d (x i)) := by
    have hh : C (X x i) + c (Y i) = C Y + c (x i) := hsum _ _ c
    rcases hd (x i) with hh0|hh1
    · have he : D (X x i) = 2 := by
        have hh : D (X x i) + d (Y i) = D Y + d (x i) := hsum _ _ d
        linarith only [hh,hDY i,hdY,hh0]
      have hmem : X x i ∈ R := mem_filter.mpr ⟨hX x hx i,he.ge,fun _ => he⟩
      rw [hh0]
      unfold l
      linarith only [hh,hopt _ hmem]
    have hmem : X x i ∈ U := by
      refine mem_filter.mpr ⟨hX x hx i,fun j => ?_⟩
      by_cases he : j = i <;> simp [X,he,hh1,hDY]
    rw [hh1]
    linarith only [hh,hbest _ hmem]
  have hcost := sum_le_sum (s := univ) fun i _ => hrow i
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hcost
  change C Y ≤ C x + 3*l*(3-D x) at hcost
  change C Z ≤ 0
  have hel : C Y - C Z = 3*l := by unfold l; ring
  linarith only [hcost,hfee,hel]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4}

omit [Fintype V] in
/-- The two copies of a permitted split can use independent choices first.
At a fixed price, repeat the cheaper row. -/
theorem test_of_independent {x : Fin 3 → E → Bool} {H : Fin 3 → Finset E}
    (hx : ∀ j, Parity g (x j)) (ha : ∀ j b, Away g u (color (x j) b ∪ H j))
    (hst : ∀ j, ∃ i, allowedSplit s i ∧ cutState (x j ∘ r) = testState s i j)
    (c : (E → Bool) → Finset E → ℝ) :
    ∃ i y J, testRows g u r s i y J ∧ (∑ j, c (y j) (J j)) ≤ ∑ j, c (x j) (H j) := by
  by_cases hs : s = 0
  · refine ⟨0,x,H,⟨.inl hs,hx,ha,?_⟩,le_rfl⟩
    intro j
    obtain ⟨i,_,hi⟩ := hst j
    simpa [testState,hs] using hi
  obtain ⟨k,hk,hle⟩ : ∃ k : Fin 3, k ≠ 0 ∧
      2 * c (x k) (H k) ≤ c (x 1) (H 1) + c (x 2) (H 2) := by
    rcases le_total (c (x 1) (H 1)) (c (x 2) (H 2)) with h|h
    · exact ⟨1,by decide,by linarith⟩
    exact ⟨2,by decide,by linarith⟩
  obtain ⟨i,hi,hik⟩ := hst k
  obtain ⟨l,_,hl⟩ := hst 0
  have h₀ : cutState (x 0 ∘ r) = 0 := by simpa [testState,hs] using hl
  have h₁ : cutState (x k ∘ r) = i := by
    fin_cases k <;> first | contradiction | simpa [testState,hs] using hik
  let t := ![0,k,k]
  refine ⟨i,x ∘ t,H ∘ t,⟨hi,fun j => hx _,fun j => ha _,?_⟩,?_⟩
  · intro j
    fin_cases j <;> simp [t,testState,hs,h₀,h₁]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change c (x 0) (H 0) + c (x k) (H k) + c (x k) (H k) ≤ _
  linarith only [hle]

#print axioms test_of_independent

/-- Passing every nonnegative scalar test is equivalent to a single
triple with at least two differences. For all real coefficients, use
exactly two. A repeated split can differ between its two positions. -/
theorem comparison_iff (g : E → V × V) (u : V) (r : Fin 4 → E) (s : Fin 4)
    (w : E → ℝ) (C : V → (E → Bool) → ℝ) (e f : E) (P : Prop) :
    (∀ l : ℝ, 0 ≤ l ∨ P → ∃ i x H, testRows g u r s i x H ∧
      (∑ j, (rowExcess w C (x j) (H j) + l * (2 - 3 * diff (x j e) (x j f)))) ≤ 0) ↔
    ∃ (x : Fin 3 → E → Bool) (H : Fin 3 → Finset E),
      (∀ j, Parity g (x j)) ∧ (∀ j b, Away g u (color (x j) b ∪ H j)) ∧
      (∀ j, ∃ i, allowedSplit s i ∧ cutState (x j ∘ r) = testState s i j) ∧
      2 ≤ (∑ j, diff (x j e) (x j f)) ∧ (P → (∑ j, diff (x j e) (x j f)) = 2) ∧
      (∑ j, rowExcess w C (x j) (H j)) ≤ 0 := by
  let A := (E → Bool) × Finset E
  let B (j : Fin 3) (a : A) := Parity g a.1 ∧ (∀ b, Away g u (color a.1 b ∪ a.2)) ∧
    ∃ i, allowedSplit s i ∧ cutState (a.1 ∘ r) = testState s i j
  let c (a : A) := rowExcess w C a.1 a.2
  let d (a : A) := diff (a.1 e) (a.1 f)
  constructor
  · intro h
    have hd (a) : d a = 0 ∨ d a = 1 := by unfold d diff; split <;> simp
    have hpass (l : ℝ) (hl : 0 ≤ l ∨ P) : ∃ y : Fin 3 → A, (∀ j, B j (y j)) ∧
        (∑ j, (c (y j) + l * (2 - 3 * d (y j)))) ≤ 0 := by
      obtain ⟨i,x,H,hr,hc⟩ := h l hl
      exact ⟨fun j => (x j,H j),fun j =>
        ⟨hr.2.1 j,hr.2.2.1 j,i,hr.1,hr.2.2.2 j⟩,hc⟩
    obtain ⟨y,hy,h2,hP,hc⟩ := three_choices B c d hd P hpass
    exact ⟨fun j => (y j).1,fun j => (y j).2,fun j => (hy j).1,fun j => (hy j).2.1,
      fun j => (hy j).2.2,h2,hP,hc⟩
  rintro ⟨x,H,hx,ha,hst,h2,hP,hc⟩ l hl
  obtain ⟨i,y,J,ht,hle⟩ := test_of_independent hx ha hst
    (fun x H => rowExcess w C x H + l * (2 - 3 * diff (x e) (x f)))
  refine ⟨i,y,J,ht,hle.trans ?_⟩
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  apply add_nonpos hc
  rcases hl with hl|hl
  · exact mul_nonpos_of_nonneg_of_nonpos hl (by linarith only [h2])
  rw [hP hl]
  ring_nf
  exact le_rfl

#print axioms comparison_iff
end
end RailBridge.Paired
