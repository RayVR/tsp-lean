import SubtourSquares

/-!
Order-one projection and convexity of `SubtourSquares.SubtourSOS`.

Main results:
- Product moments of a box vector obey `Localizing.PSD d` for each order `d`.
- The order-one projection of `SubtourSOS 0` equals `LiftedSubtour.feasible 1`.
- A finite convex mixture of `SubtourSOS d` functionals obeys `SubtourSOS d`.
-/

namespace SquareProjection

open LiteralLifting Localizing LiftedSubtour SubtourSquares

section IndependentMoments

variable {E : Type*} [DecidableEq E]

private theorem quad_prod_nonneg (p : E → ℝ)
    (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e ≤ 1) :
    ∀ (U : Finset E) (T : Type) [Fintype T] (S : T → Finset E) (y : T → ℝ),
      (∀ i, S i ⊆ U) →
      0 ≤ ∑ i : T, ∑ j : T, y i * y j * ∏ e ∈ S i ∪ S j, p e := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro T _ S y hS
    have hEq :
        (∑ i : T, ∑ j : T, y i * y j * ∏ e ∈ S i ∪ S j, p e) =
          (∑ i : T, y i) * (∑ j : T, y j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi : S i = ∅ := Finset.subset_empty.mp (hS i)
      have hj : S j = ∅ := Finset.subset_empty.mp (hS j)
      rw [hi, hj]
      simp
    rw [hEq]
    exact mul_self_nonneg _
  | @insert a U _ ih =>
    intro T _ S y hS
    let S' : T → Finset E := fun i => (S i).erase a
    let y₀ : T → ℝ := fun i => if a ∈ S i then 0 else y i
    have hS' : ∀ i : T, S' i ⊆ U := by
      intro i e he
      have hmem := Finset.mem_erase.mp he
      exact (Finset.mem_insert.mp (hS i hmem.2)).resolve_left hmem.1
    have hterm :
        ∀ i j : T,
          y i * y j * ∏ e ∈ S i ∪ S j, p e =
            (1 - p a) * (y₀ i * y₀ j * ∏ e ∈ S' i ∪ S' j, p e) +
              p a * (y i * y j * ∏ e ∈ S' i ∪ S' j, p e) := by
      intro i j
      have hunion : S' i ∪ S' j = (S i ∪ S j).erase a := by
        ext e
        simp only [S', Finset.mem_union, Finset.mem_erase]
        tauto
      rw [hunion]
      by_cases hi : a ∈ S i
      · have hprod : ∏ e ∈ S i ∪ S j, p e = p a * ∏ e ∈ (S i ∪ S j).erase a, p e :=
          (Finset.mul_prod_erase (S i ∪ S j) p (Finset.mem_union_left _ hi)).symm
        simp only [y₀, hi, ↓reduceIte, hprod]
        ring
      · by_cases hj : a ∈ S j
        · have hprod : ∏ e ∈ S i ∪ S j, p e = p a * ∏ e ∈ (S i ∪ S j).erase a, p e :=
            (Finset.mul_prod_erase (S i ∪ S j) p (Finset.mem_union_right _ hj)).symm
          simp only [y₀, hi, hj, ↓reduceIte, hprod]
          ring
        · have herase : (S i ∪ S j).erase a = S i ∪ S j :=
            Finset.erase_eq_of_not_mem (by simp [hi, hj])
          simp only [y₀, hi, hj, ↓reduceIte, herase]
          ring
    have hsplit :
        (∑ i : T, ∑ j : T, y i * y j * ∏ e ∈ S i ∪ S j, p e) =
          (1 - p a) * (∑ i : T, ∑ j : T, y₀ i * y₀ j * ∏ e ∈ S' i ∪ S' j, p e) +
            p a * (∑ i : T, ∑ j : T, y i * y j * ∏ e ∈ S' i ∪ S' j, p e) := by
      calc ∑ i : T, ∑ j : T, y i * y j * ∏ e ∈ S i ∪ S j, p e
          = ∑ i : T, ∑ j : T,
              ((1 - p a) * (y₀ i * y₀ j * ∏ e ∈ S' i ∪ S' j, p e) +
                p a * (y i * y j * ∏ e ∈ S' i ∪ S' j, p e)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
        _ = (1 - p a) * (∑ i : T, ∑ j : T, y₀ i * y₀ j * ∏ e ∈ S' i ∪ S' j, p e) +
              p a * (∑ i : T, ∑ j : T, y i * y j * ∏ e ∈ S' i ∪ S' j, p e) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr (h1 a)) (ih T S' y₀ hS'))
      (mul_nonneg (h0 a) (ih T S' y hS'))

/-- Product moments of a box vector obey `PSD d` at each order `d`. -/
theorem psd_prod_of_box (p : E → ℝ) (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e ≤ 1) (d : ℕ) :
    PSD d (fun S => ∏ e ∈ S, p e) := by
  intro T _ S y _
  exact quad_prod_nonneg p h0 h1 (Finset.univ.biUnion S) T S y
    (fun i => Finset.subset_biUnion_of_mem S (Finset.mem_univ i))

/-- `pointMoments x` obeys `PSD d` at each order `d` for a box point `x`. -/
theorem psd_pointMoments_of_box {V : Type*} [DecidableEq V] (x : V → V → ℝ)
    (h0 : ∀ i j : V, 0 ≤ x i j) (h1 : ∀ i j : V, x i j ≤ 1) (d : ℕ) :
    PSD d (pointMoments x) :=
  psd_prod_of_box (fun e : V × V => x e.1 e.2) (fun e => h0 e.1 e.2) (fun e => h1 e.1 e.2) d

/-- If `0 ≤ M ∅`, then `PSD 0 M`. -/
theorem psd_zero_of_nonneg {M : Finset E → ℝ} (h0 : 0 ≤ M ∅) : PSD 0 M := by
  intro T _ S y hS
  have hEq :
      (∑ i : T, ∑ j : T, y i * y j * M (S i ∪ S j)) =
        ((∑ i : T, y i) * (∑ j : T, y j)) * M ∅ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : S i = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS i))
    have hj : S j = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS j))
    rw [hi, hj, Finset.empty_union]
  rw [hEq]
  exact mul_nonneg (mul_self_nonneg _) h0

/-- `PSD 0 M` is equivalent to `0 ≤ M ∅`. -/
theorem psd_zero_iff (M : Finset E → ℝ) : PSD 0 M ↔ 0 ≤ M ∅ :=
  ⟨fun h => psd_nonneg h (by simp), psd_zero_of_nonneg⟩

end IndependentMoments

section OrderOneProjection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A `SubtourSOS 0` functional gives a `feasible 1` point at singletons. -/
theorem feasible_of_subtourSOS_zero {m : Finset (V × V) → ℝ} (h : SubtourSOS 0 m) :
    feasible 1 (fun i j => m {(i, j)}) := by
  have hfeas := feasible_eval h ∅ [] (by simp)
  simpa [eval, h.norm] using hfeas

/-- A `feasible 1` point `x` gives `SubtourSOS 0 (pointMoments x)`. -/
theorem pointMoments_subtourSOS_zero (x : V → V → ℝ) (hx : feasible 1 x) :
    SubtourSOS 0 (pointMoments x) where
  norm := by
    simp [pointMoments]
  psd := psd_pointMoments_of_box x hx.nonneg_x hx.le_q 1
  subtour_psd f hf := by
    refine psd_zero_of_nonneg ?_
    have hsub := hx.subtour f hf
    rw [mul_one] at hsub
    have hcut :
        ∑ e ∈ cutEdges f, x e.1 e.2 =
          ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => f i ≠ f j), x i j := by
      unfold cutEdges
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    have hval :
        subtourResidual (pointMoments x) f ∅ =
          (1 / 2 : ℝ) * (∑ e ∈ cutEdges f, x e.1 e.2) - 2 := by
      unfold subtourResidual linearResidual pointMoments
      simp only [Finset.prod_empty, mul_one, Finset.not_mem_empty, not_false_eq_true,
        Finset.prod_insert, ← Finset.mul_sum]
      ring
    rw [hval, hcut]
    exact sub_nonneg.mpr hsub
  symm U hU i j := by
    have hEmpty : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hEmpty
    simpa [pointMoments] using hx.symm i j
  diag U hU i := by
    have hEmpty : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hEmpty
    simpa [pointMoments] using hx.diag i
  row_sum U hU i := by
    have hEmpty : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    subst hEmpty
    simpa [pointMoments] using hx.row_sum i

/-- The order-one projection of `SubtourSOS 0` equals `feasible 1`. -/
theorem subtourSOS_zero_projection_iff (x : V → V → ℝ) :
    (∃ m : Finset (V × V) → ℝ, SubtourSOS 0 m ∧ ∀ i j : V, m {(i, j)} = x i j) ↔
      feasible 1 x := by
  constructor
  · rintro ⟨m, hm, hproj⟩
    have hfeas := feasible_of_subtourSOS_zero hm
    have hEq : (fun i j => m {(i, j)}) = x := funext fun i => funext fun j => hproj i j
    rwa [hEq] at hfeas
  · intro hx
    refine ⟨pointMoments x, pointMoments_subtourSOS_zero x hx, ?_⟩
    intro i j
    simp [pointMoments]

end OrderOneProjection

section Convexity

/-- A nonnegative linear combination of `PSD d` functionals obeys `PSD d`. -/
theorem psd_mixture {E ι : Type*} [DecidableEq E] {d : ℕ}
    (s : Finset ι) (w : ι → ℝ) (M : ι → Finset E → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hM : ∀ k ∈ s, PSD d (M k)) :
    PSD d (fun U => ∑ k ∈ s, w k * M k U) := by
  intro T _ S y hS
  have hEq :
      (∑ i : T, ∑ j : T, y i * y j * ∑ k ∈ s, w k * M k (S i ∪ S j)) =
        ∑ k ∈ s, w k * ∑ i : T, ∑ j : T, y i * y j * M k (S i ∪ S j) := by
    calc ∑ i : T, ∑ j : T, y i * y j * ∑ k ∈ s, w k * M k (S i ∪ S j)
        = ∑ i : T, ∑ j : T, ∑ k ∈ s, w k * (y i * y j * M k (S i ∪ S j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = ∑ i : T, ∑ k ∈ s, ∑ j : T, w k * (y i * y j * M k (S i ∪ S j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ i : T, ∑ j : T, w k * (y i * y j * M k (S i ∪ S j)) := Finset.sum_comm
      _ = ∑ k ∈ s, w k * ∑ i : T, ∑ j : T, y i * y j * M k (S i ∪ S j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [← Finset.mul_sum]
  rw [hEq]
  exact Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (hM k hk T S y hS)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite convex mixture of `SubtourSOS d` functionals obeys `SubtourSOS d`. -/
theorem subtourSOS_mixture {ι : Type*} {d : ℕ}
    (s : Finset ι) (w : ι → ℝ) (m : ι → Finset (V × V) → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    (hm : ∀ k ∈ s, SubtourSOS d (m k)) :
    SubtourSOS d (fun U => ∑ k ∈ s, w k * m k U) where
  norm := by
    calc ∑ k ∈ s, w k * m k ∅
        = ∑ k ∈ s, w k * 1 := Finset.sum_congr rfl fun k hk => by rw [(hm k hk).norm]
      _ = ∑ k ∈ s, w k := by simp
      _ = 1 := hsum
  psd := psd_mixture s w m hw fun k hk => (hm k hk).psd
  subtour_psd f hf := by
    have hEq :
        subtourResidual (fun U => ∑ k ∈ s, w k * m k U) f =
          fun U => ∑ k ∈ s, w k * subtourResidual (m k) f U := by
      funext U
      unfold subtourResidual linearResidual
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
        ring
    rw [hEq]
    exact psd_mixture s w (fun k => subtourResidual (m k) f) hw
      fun k hk => (hm k hk).subtour_psd f hf
  symm U hU i j :=
    Finset.sum_congr rfl fun k hk => by rw [(hm k hk).symm U hU i j]
  diag U hU i :=
    Finset.sum_eq_zero fun k hk => by rw [(hm k hk).diag U hU i, mul_zero]
  row_sum U hU i := by
    calc ∑ j : V, ∑ k ∈ s, w k * m k (insert (i, j) U)
        = ∑ k ∈ s, ∑ j : V, w k * m k (insert (i, j) U) := Finset.sum_comm
      _ = ∑ k ∈ s, w k * ∑ j : V, m k (insert (i, j) U) :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k ∈ s, w k * (2 * m k U) :=
            Finset.sum_congr rfl fun k hk => by rw [(hm k hk).row_sum U hU i]
      _ = 2 * ∑ k ∈ s, w k * m k U := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring

/-- A binary convex combination of `SubtourSOS d` functionals obeys `SubtourSOS d`. -/
theorem subtourSOS_convex {d : ℕ} {m₁ m₂ : Finset (V × V) → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : SubtourSOS d m₁) (h₂ : SubtourSOS d m₂) :
    SubtourSOS d (fun U => a * m₁ U + b * m₂ U) := by
  let w : Bool → ℝ := fun c => if c then a else b
  let m : Bool → Finset (V × V) → ℝ := fun c => if c then m₁ else m₂
  have hmix := subtourSOS_mixture Finset.univ w m
    (fun c _ => by cases c <;> simp [w, ha, hb])
    (by simpa [w] using hab)
    (fun c _ => by cases c <;> simpa [m] using (by first | exact h₁ | exact h₂))
  have hEq : (fun U => ∑ c : Bool, w c * m c U) = fun U => a * m₁ U + b * m₂ U := by
    funext U
    simp [w, m]
  rwa [hEq] at hmix

end Convexity

#print axioms psd_prod_of_box
#print axioms psd_pointMoments_of_box
#print axioms psd_zero_of_nonneg
#print axioms psd_zero_iff
#print axioms feasible_of_subtourSOS_zero
#print axioms pointMoments_subtourSOS_zero
#print axioms subtourSOS_zero_projection_iff
#print axioms psd_mixture
#print axioms subtourSOS_mixture
#print axioms subtourSOS_convex

end SquareProjection
