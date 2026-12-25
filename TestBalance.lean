import ForkQuota
import RepairLevels
import RankBalance

/-!
# Prices and rows that realize the same repair rate

The row distribution is a mixture of root tests. Each test has three
positions of equal mass. The mean charge is zero and all paid edges
attain the same maximum repair frequency.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I J : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] {g : E → V × V} {u : V} {r : Fin 4 → E} {s : Fin 4}

/-- A failed test with a sharp lower bound on the repair frequency.
The distribution meets the bound on every edge and attains it on
every paid edge. Any row price can select a test triple. -/
structure BalancedTest (g : E → V × V) (u : V) (r : Fin 4 → E) (s : Fin 4)
    (w : E → ℝ) (c : (E → Bool) → ℝ) (ρ : ℝ)
    (p : I → ℝ) (x : I → E → Bool) (H : I → Finset E) : Prop where
  high : 1/6 < ρ
  prices : w ∈ stdSimplex ℝ E
  mass : p ∈ stdSimplex ℝ I
  even : ∀ i, Parity g (x i)
  away : ∀ i b, Away g u (color (x i) b ∪ H i)
  lower : ∀ j y F, testRows g u r s j y F →
    18 * ρ ≤ ∑ k, (6 * (∑ d ∈ F k, w d) + c (y k))
  select : ∀ f : (E → Bool) → Finset E → ℝ,
    ∃ j y F, testRows g u r s j y F ∧
      (∑ k, f (y k) (F k)) ≤ 3 * ∑ i, p i * f (x i) (H i)
  charge : (∑ i, p i * c (x i)) = 0
  bound : ∀ e, (∑ i, if e ∈ H i then p i else 0) ≤ ρ
  paid : ∀ e, 0 < w e → (∑ i, if e ∈ H i then p i else 0) = ρ
  optimal : ∀ i, 0 < p i → ∃ k : Fin 3,
    (∃ j, allowedSplit s j ∧ cutState (x i ∘ r) = testState s j k) ∧
    ∀ y F, Parity g y → (∀ b, Away g u (color y b ∪ F)) →
      (∃ j, allowedSplit s j ∧ cutState (y ∘ r) = testState s j k) →
      6 * (∑ e ∈ H i, w e) + c (x i) ≤ 6 * (∑ e ∈ F, w e) + c y

/-- In particular, each row of positive mass uses a cheapest repair. -/
theorem BalancedTest.cheapest {w : E → ℝ} {c : (E → Bool) → ℝ} {ρ : ℝ}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    (h : BalancedTest g u r s w c ρ p x H) (i : I) (hi : 0 < p i)
    (D : Finset E) (hD : ∀ b, Away g u (color (x i) b ∪ D)) :
    (∑ e ∈ H i, w e) ≤ ∑ e ∈ D, w e := by
  obtain ⟨_,hs,hmin⟩ := h.optimal i hi
  linarith only [hmin (x i) D (h.even i) hD hs]

theorem mean_triples (p : I → ℝ) (f : I → Fin 3 → ℝ) :
    (∑ i : I × Fin 3, p i.1 / 3 * f i.1 i.2) * 3 = ∑ i, p i * ∑ j, f i j := by
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_sum]
  ring

theorem triple_pay (H : Fin 3 → Finset E) (x : Fin 3 → E → Bool)
    (z : J → (E → Bool) → ℝ) (w : E → ℝ) (a : J → ℝ) :
    (∑ e, w e * (6 * ∑ i, if e ∈ H i then (1:ℝ) else 0)) +
        (∑ j, a j * ∑ i, z j (x i)) =
      ∑ i, (6 * (∑ e ∈ H i, w e) + ∑ j, a j * z j (x i)) := by
  simp only [mul_left_comm (w _) (6:ℝ),← mul_sum,sum_add_distrib]
  congr 1
  · simp only [mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [mul_sum]
  rw [sum_comm]

private theorem cheapest_position {x : Fin 3 → E → Bool} {H : Fin 3 → Finset E}
    {j : Fin 4} {c : (E → Bool) → Finset E → ℝ}
    (h : testRows g u r s j x H)
    (hmin : ∀ l y D, testRows g u r s l y D →
      (∑ k, c (x k) (H k)) ≤ ∑ k, c (y k) (D k))
    (i : Fin 3) (z : E → Bool) (F : Finset E) (hz : Parity g z)
    (hf : ∀ b, Away g u (color z b ∪ F))
    (hs : ∃ l, allowedSplit s l ∧ cutState (z ∘ r) = testState s l i) :
    c (x i) (H i) ≤ c z F := by
  let D k := if k = i then F else H k
  let y k := if k = i then z else x k
  have hy (k) : Parity g (y k) := by
    by_cases hk : k = i
    · simpa [y,hk] using hz
    simpa [y,hk] using h.2.1 k
  have ha (k b) : Away g u (color (y k) b ∪ D k) := by
    by_cases hk : k = i
    · simpa [y,D,hk] using hf b
    simpa [y,D,hk] using h.2.2.1 k b
  have ht (k) : ∃ l, allowedSplit s l ∧ cutState (y k ∘ r) = testState s l k := by
    by_cases hk : k = i
    · simpa [y,hk] using hs
    exact ⟨j,h.1,by simpa [y,hk] using h.2.2.2 k⟩
  obtain ⟨l,a,B,htest,hcost⟩ := test_of_independent hy ha ht c
  by_contra! hbad
  apply not_lt.mpr ((hmin l a B htest).trans hcost)
  refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,?_⟩
  · by_cases hk : k = i
    · simpa [y,D,hk] using hbad.le
    simp [y,D,hk]
  simpa [y,D] using hbad

/-- If the local restrictions are feasible without repair prices,
a failure has one distribution with equal use of every paid edge. -/
theorem balance_test [Nonempty E] (z : J → (E → Bool) → ℝ)
    (hzero : ∀ a : J → ℝ, (∀ j, 0 ≤ a j) →
      ∃ i x H, testRows g u r s i x H ∧ (∑ k, ∑ j, a j * z j (x k)) ≤ 0)
    {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) {b : J → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hfail : ∀ i x H, testRows g u r s i x H →
      3 * (∑ e, v e) < ∑ k, (6 * (∑ e ∈ H k, v e) + ∑ j, b j * z j (x k))) :
    ∃ (w : E → ℝ) (a : J → ℝ) (ρ : ℝ) (L : Type) (_ : Fintype L)
      (p : L → ℝ) (x : L → E → Bool) (H : L → Finset E),
      (∀ j, 0 ≤ a j) ∧ BalancedTest g u r s w (fun y => ∑ j, a j * z j y) ρ p x H ∧
      (∀ j, (∑ i, p i * z j (x i)) ≤ 0) ∧
      (∀ j, 0 < a j → (∑ i, p i * z j (x i)) = 0) := by
  classical
  let T := {t : Fin 4 × (Fin 3 → E → Bool) × (Fin 3 → Finset E) //
    testRows g u r s t.1 t.2.1 t.2.2}
  let X (t : T) := t.val.2.1
  let F (t : T) := t.val.2.2
  let R (t : T) (e : E) := 6 * ∑ k, if e ∈ F t k then (1:ℝ) else 0
  let Z (t : T) (j : J) := ∑ k, z j (X t k)
  have hf (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) : ∃ t : T, (∑ j, a j * Z t j) ≤ 0 := by
    obtain ⟨i,x,H,ht,h⟩ := hzero a ha
    refine ⟨⟨(i,x,H),ht⟩,?_⟩
    simp only [Z,X,mul_sum]
    rwa [sum_comm]
  have hbad (t : T) : 3 * (∑ e, v e) < (∑ e, v e * R t e) + ∑ j, b j * Z t j := by
    rw [show (∑ e, v e * R t e) + ∑ j, b j * Z t j = _ from triple_pay (F t) (X t) z v b]
    exact hfail _ _ _ t.property
  obtain ⟨d,q,w,a,hd,hq,hw,ha,hz,hr,hmin,hze,hre,hme⟩ :=
    forced_balance R Z hf hv hb hbad
  let p (i : T × Fin 3) := q i.1 / 3
  let x (i : T × Fin 3) := X i.1 i.2
  let H (i : T × Fin 3) := F i.1 i.2
  let c (y : E → Bool) := ∑ j, a j * z j y
  have hbound (j : J) : (∑ i, p i * z j (x i)) * 3 = ∑ t, q t * Z t j :=
    mean_triples q (fun t k => z j (X t k))
  have htight (j) (hj : 0 < a j) : (∑ i, p i * z j (x i)) = 0 := by
    linarith only [hbound j,hze j hj]
  have hrate (e : E) : (∑ i, if e ∈ H i then p i else 0) * 18 = ∑ t, q t * R t e := by
    have hh := mean_triples q (fun t k => if e ∈ F t k then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at hh
    simp only [p,H,R,mul_left_comm (q _) (6:ℝ),← mul_sum]
    linarith only [hh]
  have hmin' (i y D) (hy : testRows g u r s i y D) :
      d ≤ ∑ k, (6 * (∑ e ∈ D k, w e) + c (y k)) :=
    (hmin ⟨(i,y,D),hy⟩).trans_eq (triple_pay D y z w a)
  refine ⟨w,a,d/18,T × Fin 3,inferInstance,p,x,H,ha,?_,fun j => by
    linarith only [hbound j,hz j],htight⟩
  refine ⟨by linarith only [hd],hw,⟨fun i => div_nonneg (hq.1 _) (by norm_num),?_⟩,
    fun i => i.1.property.2.1 i.2,fun i => i.1.property.2.2.1 i.2,
    fun i y D hy => by linarith only [hmin' i y D hy],?_,?_,
    fun e => by linarith only [hrate e,hr e],fun e he => by linarith only [hrate e,hre e he],?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      ← mul_sum,← sum_div,hq.2]
    norm_num
  · intro f
    have hs : (∑ i, p i * f (x i) (H i)) * 3 =
        ∑ t, q t * ∑ j, f (X t j) (F t j) := mean_triples q (fun t j => f (X t j) (F t j))
    obtain ⟨t,_,hle⟩ := exists_min_image (univ : Finset T)
      (fun t => ∑ j, f (X t j) (F t j)) (by
        obtain ⟨t,_⟩ := hf (fun _ => 0) (fun _ => le_rfl)
        exact ⟨t,mem_univ _⟩)
    refine ⟨_,_,_,t.property,?_⟩
    rw [mul_comm,hs]
    have := sum_le_sum (s := univ) fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (hq.1 i)
    rwa [← sum_mul,hq.2,one_mul] at this
  · rw [show (∑ i, p i * c (x i)) = _ from mean_exchange p a (fun i j => z j (x i))]
    apply sum_eq_zero
    intro j _
    by_cases hj : 0 < a j
    · rw [htight j hj,mul_zero]
    rw [le_antisymm (not_lt.mp hj) (ha j),zero_mul]
  intro i hi
  have hq' : 0 < q i.1 := by unfold p at hi; linarith
  refine ⟨i.2,⟨i.1.val.1,i.1.property.1,i.1.property.2.2.2 i.2⟩,?_⟩
  apply cheapest_position i.1.property (c := fun y H => 6 * (∑ e ∈ H, w e) + c y) _ i.2
  intro _ _ _ hD
  exact (triple_pay (F i.1) (X i.1) z w a).symm.trans_le
    ((hme i.1 hq').trans_le (hmin' _ _ _ hD))

#print axioms balance_test

end
end RailBridge.Paired
