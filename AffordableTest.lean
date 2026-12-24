import LevelTrade

/-!
# A repair budget with any finite list of charges

Keep the root test. Select the distribution of rows and repairs
at the same time. Price each charge with a nonnegative coefficient.
The resulting inequalities are equivalent to one distribution with
nonpositive mean for each charge and repair probability at most one sixth.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I J : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I] [Fintype J]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4} {p : I → ℝ}
    {x : I → E → Bool} {H : I → Finset E} {q : J → ℝ} {y : J → E → Bool} {F : J → Finset E}

/-- A distribution with the specified root masses and an edge budget.
The marks and the comparison can vary independently of this definition. -/
structure AffordableTest (g : E → V × V) (u : V) (r : Fin 4 → E) (s : Fin 4)
    (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E) : Prop where
  mass : p ∈ stdSimplex ℝ I
  even : ∀ i, Parity g (x i)
  away : ∀ i b, Away g u (color (x i) b ∪ H i)
  root : RootMass s p (fun i => cutState (x i ∘ r))
  bound : ∀ e, (∑ i, if e ∈ H i then p i else 0) ≤ 1/6

theorem AffordableTest.price (h : AffordableTest g u r s p x H) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) : 6 * (∑ i, p i * ∑ e ∈ H i, w e) ≤ ∑ e, w e := by
  rw [repair_load,mul_sum]
  exact sum_le_sum fun e _ => by linarith only [mul_le_mul_of_nonneg_left (h.bound e) (hw e)]

/-- The loss on the charges must pay for the entire gap at the optimum. -/
theorem BalancedTest.charge_gap {w : E → ℝ} {c : (E → Bool) → ℝ} {ρ : ℝ}
    (h : BalancedTest g u r s w c ρ p x H) (b : AffordableTest g u r s q y F) :
    6 * ρ - 1 ≤ ∑ j, q j * c (y j) := by
  have hq := (b.price h.prices.1).trans_eq h.prices.2
  linarith only [hq,h.alternative b.mass b.even b.root b.away]

/-- Select the cheaper permitted split twice when the test repeats it. -/
theorem AffordableTest.reply (h : AffordableTest g u r s p x H) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) {c : (E → Bool) → ℝ} (hc : (∑ i, p i * c (x i)) ≤ 0) :
    ∃ j y F, testRows g u r s j y F ∧
      (∑ k, (6 * (∑ e ∈ F k, w e) + c (y k))) ≤ 3 * ∑ e, w e := by
  let f (z : E → Bool) (D : Finset E) := 6 * (∑ e ∈ D, w e) + c z
  obtain ⟨a,_,ht,ha⟩ := h.root.select h.mass (fun i => f (x i) (H i))
  obtain ⟨j,y,F,hy,hy'⟩ := test_of_independent (x := x ∘ a) (H := H ∘ a)
    (fun _ => h.even _) (fun _ => h.away _) ht f
  refine ⟨j,y,F,hy,(hy'.trans ha).trans ?_⟩
  simp only [f,mul_add,sum_add_distrib,mul_left_comm (p _) 6,← mul_sum]
  linarith only [hc,h.price hw]

/-- Price all edge and charge constraints in one finite alternative. -/
theorem affordable_iff (g : E → V × V) (u : V) (r : Fin 4 → E) (s : Fin 4)
    (z : J → (E → Bool) → ℝ) :
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∀ a : J → ℝ, (∀ j, 0 ≤ a j) →
      ∃ j y F, testRows g u r s j y F ∧
        (∑ k, (6 * (∑ e ∈ F k, w e) + ∑ i, a i * z i (y k))) ≤ 3 * ∑ e, w e) ↔
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E),
      AffordableTest g u r s p x H ∧ ∀ j, (∑ i, p i * z j (x i)) ≤ 0 := by
  classical
  constructor
  case mpr =>
    rintro ⟨I,hI,p,x,H,h,hz⟩ w hw a ha
    refine h.reply hw (c := fun y => ∑ i, a i * z i y) ?_
    rw [mean_exchange p a (fun i j => z j (x i))]
    exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha j) (hz j)
  intro h
  let T := {t : Fin 4 × (Fin 3 → E → Bool) × (Fin 3 → Finset E) //
    testRows g u r s t.1 t.2.1 t.2.2}
  let X (t : T) := t.val.2.1
  let F (t : T) := t.val.2.2
  let R (t : T) (e : E) := 6 * ∑ k, if e ∈ F t k then (1:ℝ) else 0
  let Z (t : T) (j : J) := ∑ k, z j (X t k)
  let b : E ⊕ J → ℝ := Sum.elim (fun _ => 3) (fun _ => 0)
  let L (t : T) := Sum.elim (R t) (Z t)
  obtain ⟨q,hq,ht,hload⟩ := load_distribution (b := b) L (by
    intro d hd
    let w (e) := d (.inl e)
    let a (j) := d (.inr j)
    obtain ⟨j,y,H,hy,hh⟩ := h w (fun _ => hd _) a (fun _ => hd _)
    refine ⟨⟨(j,y,H),hy⟩,?_⟩
    rw [← triple_pay] at hh
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [L,R,Z,F,X,b,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,
      mul_comm _ (d _),mul_zero,← sum_mul _ _ (3:ℝ)]
    rw [mul_comm _ (3:ℝ)]
    exact hh)
  let p (i : T × Fin 3) := q i.1 / 3
  let x (i : T × Fin 3) := X i.1 i.2
  let H (i : T × Fin 3) := F i.1 i.2
  have hp : p ∈ stdSimplex ℝ (T × Fin 3) := by
    refine ⟨fun i => div_nonneg (hq _) (by norm_num),?_⟩
    rw [Fintype.sum_prod_type]
    simp only [p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      ← mul_sum,← sum_div,ht]
    norm_num
  refine ⟨_,inferInstance,p,x,H,⟨hp,fun i => i.1.property.2.1 i.2,
    fun i b => i.1.property.2.2.1 i.2 b,?_,?_⟩,?_⟩
  · refine RootMass.of_select hp fun f => ?_
    let cost (t : T) := ∑ k, f (testState s t.val.1 k)
    obtain ⟨t,_,hle⟩ := exists_min_image univ cost (by
      obtain ⟨t,ht,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ t, q t ≠ 0 by rw [ht]; norm_num)
      exact ⟨t,ht⟩)
    refine ⟨t.val.1,t.property.1,?_⟩
    have hl := sum_le_sum (s := univ) fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (hq i)
    rw [← sum_mul,ht,one_mul] at hl
    rw [mul_comm,mean_triples q (fun t k => f (cutState (X t k ∘ r)))]
    refine hl.trans_eq (sum_congr rfl fun t _ => congrArg _ ?_)
    exact sum_congr rfl fun k _ => congrArg f (t.property.2.2.2 k).symm
  · intro e
    have hh := mean_triples q (fun t k => if e ∈ F t k then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at hh
    have hl : (∑ t, q t * R t e) ≤ 3 := hload (.inl e)
    simp only [R,mul_left_comm (q _) (6:ℝ),← mul_sum] at hl
    unfold p H
    linarith only [hh,hl]
  intro j
  have hl : (∑ t, q t * Z t j) ≤ 0 := hload (.inr j)
  have hf : (∑ i, p i * z j (x i)) * 3 = ∑ t, q t * Z t j :=
    mean_triples q (fun t k => z j (X t k))
  linarith only [hf,hl]

#print axioms affordable_iff
#print axioms BalancedTest.charge_gap

end
end RailBridge.Paired
