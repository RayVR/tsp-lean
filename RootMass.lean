import TestBalance

/-!
# Arbitrary distributions for one root test

Test zero gives each split mass one third. A nonzero test gives
the monochrome state mass one third. The prohibited state always
has mass zero. These conditions suffice to select three positions
whose cost is at most three times the mean.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {I : Type} [Fintype I] {s : Fin 4} {p : I → ℝ} {t : I → Fin 4}

/-- The state frequencies of a mixture of triples for one test. -/
def RootMass (s : Fin 4) (p : I → ℝ) (t : I → Fin 4) : Prop :=
  (∀ i, t i = s → p i = 0) ∧
  ∀ j, (s = 0 ∧ j ≠ 0 ∨ s ≠ 0 ∧ j = 0) →
    (∑ i, if t i = j then p i else 0) = 1/3

theorem RootMass.of_select (hp : p ∈ stdSimplex ℝ I)
    (h : ∀ c : Fin 4 → ℝ, ∃ j, allowedSplit s j ∧
      (∑ k, c (testState s j k)) ≤ 3 * ∑ i, p i * c (t i)) : RootMass s p t := by
  have hc (j : Fin 4) (d : ℝ) : ∃ a, allowedSplit s a ∧
      (∑ k, if testState s a k = j then d else 0) ≤
        3 * (∑ i, if t i = j then p i else 0) * d := by
    simpa only [mul_assoc,sum_mul,mul_ite,mul_zero,ite_mul,zero_mul] using
      h (fun k => if k = j then d else 0)
  constructor
  · intro i hi
    obtain ⟨a,ha,h₀⟩ := hc s (-1)
    have hn : (∑ k, if testState s a k = s then (-1:ℝ) else 0) = 0 := by
      rcases ha with rfl|⟨ha,hne⟩
      · simp +decide [testState,Fin.sum_univ_three]
      by_cases hs : s = 0 <;> simp +decide [hs,testState,Fin.sum_univ_three,hne,Ne.symm]
    have hle := single_le_sum (s := univ) (f := fun j => if t j = s then p j else 0)
      (fun j _ => ite_nonneg (hp.1 j) le_rfl) (mem_univ i)
    simp only [hi,if_true] at hle
    linarith only [h₀,hn,hle,hp.1 i]
  intro j hj
  have he (a) (ha : allowedSplit s a) (d : ℝ) :
      (∑ k, if testState s a k = j then d else 0) = d := by
    rcases hj with ⟨rfl,hj⟩|⟨hs,rfl⟩
    · fin_cases j <;> first | contradiction | simp +decide [testState,Fin.sum_univ_three]
    have ha' := (ha.resolve_left hs).1
    simp [testState,hs,ha',Fin.sum_univ_three]
  obtain ⟨a,ha,h₁⟩ := hc j 1
  obtain ⟨b,hb,h₂⟩ := hc j (-1)
  rw [he a ha] at h₁
  rw [he b hb] at h₂
  linarith only [h₁,h₂]

private theorem slot_weights (hp : p ∈ stdSimplex ℝ I) (h : RootMass s p t) :
    ∃ a : Fin 3 → I → ℝ, (∀ k, a k ∈ stdSimplex ℝ I) ∧
      (∀ i, (∑ k, a k i) = 3 * p i) ∧
      ∀ k i, 0 < a k i → ∃ j, allowedSplit s j ∧ t i = testState s j k := by
  have hzero (i) : t i = s → p i = 0 := h.1 i
  by_cases hs : s = 0
  · subst s
    let b : Fin 3 → Fin 4 := ![1,2,3]
    let a (k : Fin 3) (i : I) := 3 * (if t i = b k then p i else 0)
    refine ⟨a,fun k => ⟨fun i => ?_,?_⟩,?_,?_⟩
    · unfold a
      have := hp.1 i
      split <;> positivity
    · have hb : b k ≠ 0 := by fin_cases k <;> decide
      unfold a
      rw [← mul_sum,h.2 _ (.inl ⟨rfl,hb⟩)]
      norm_num
    · intro i
      by_cases hi : t i = 0
      · simp [a,hzero i hi]
      have hc : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases hc _ hi with hj|hj|hj <;> simp +decide [a,b,hj,Fin.sum_univ_three]
    intro k i hi
    refine ⟨0,.inl rfl,?_⟩
    change t i = b k
    by_contra hn
    simp [a,hn] at hi
  let a (k : Fin 3) (i : I) := if k = 0 then 3 * (if t i = 0 then p i else 0)
    else 3/2 * (if t i = 0 then 0 else p i)
  refine ⟨a,fun k => ⟨fun i => ?_,?_⟩,?_,?_⟩
  · unfold a
    have := hp.1 i
    split_ifs <;> positivity
  · have hm := h.2 _ (.inr ⟨hs,rfl⟩)
    have hn : (∑ i, if t i = 0 then 0 else p i) = 2/3 := by
      have he : (∑ i, if t i = 0 then 0 else p i) + (∑ i, if t i = 0 then p i else 0) = 1 := by
        rw [← sum_add_distrib,← hp.2]
        exact sum_congr rfl fun i _ => by split <;> simp
      linarith only [hm,he]
    by_cases hk : k = 0
    · simp only [a,if_pos hk,← mul_sum,hm]
      norm_num
    simp only [a,if_neg hk,← mul_sum,hn]
    norm_num
  · intro i
    by_cases hi : t i = 0 <;> simp [a,hi,Fin.sum_univ_three]
    ring
  intro k i hi
  by_cases hk : k = 0
  · have hz : t i = 0 := by
      by_contra hn
      simp [a,hk,hn] at hi
    obtain ⟨j,hj⟩ : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ s := by
      by_cases h₁ : s = 1
      · exact ⟨2,by decide,by rw [h₁]; decide⟩
      exact ⟨1,by decide,Ne.symm h₁⟩
    exact ⟨j,.inr hj,by simp [testState,hs,hk,hz]⟩
  have hn : t i ≠ 0 := by intro he; simp [a,hk,he] at hi
  have hne : t i ≠ s := by intro he; simp [a,hk,hzero i he] at hi
  exact ⟨t i,.inr ⟨hn,hne⟩,by fin_cases k <;> first | contradiction | simp [testState,hs]⟩

/-- The two split positions can select different permitted states.
The cheaper one suffices if the test needs a repeated split. -/
theorem RootMass.select (h : RootMass s p t) (hp : p ∈ stdSimplex ℝ I) (f : I → ℝ) :
    ∃ b : Fin 3 → I, (∀ k, 0 < p (b k)) ∧
      (∀ k, ∃ j, allowedSplit s j ∧ t (b k) = testState s j k) ∧
      (∑ k, f (b k)) ≤ 3 * ∑ i, p i * f i := by
  obtain ⟨a,ha,ht,hslot⟩ := slot_weights hp h
  have hmin (k : Fin 3) : ∃ i, 0 < a k i ∧ f i ≤ ∑ j, a k j * f j := by
    let P := univ.filter fun i => 0 < a k i
    have hn : P.Nonempty := by
      obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, a k i) ≠ 0 by
        rw [(ha k).2]; norm_num)
      exact ⟨i,mem_filter.mpr ⟨hi,lt_of_le_of_ne ((ha k).1 _) hi'.symm⟩⟩
    obtain ⟨i,hi,hle⟩ := exists_min_image P f hn
    refine ⟨i,(mem_filter.mp hi).2,?_⟩
    have hb (j) : a k j * f i ≤ a k j * f j := by
      rcases ((ha k).1 j).eq_or_lt with hj|hj
      · simp [← hj]
      exact mul_le_mul_of_nonneg_left (hle j (mem_filter.mpr ⟨mem_univ _,hj⟩)) hj.le
    simpa only [← sum_mul,(ha k).2,one_mul] using sum_le_sum (s := univ) (fun j _ => hb j)
  choose b hb hcost using hmin
  refine ⟨b,?_,fun k => hslot k _ (hb k),?_⟩
  · intro k
    have hl := single_le_sum (s := univ) (f := fun j => a j (b k))
      (fun j _ => (ha j).1 _) (mem_univ k)
    rw [ht] at hl
    linarith only [hl,hb k]
  refine le_trans (sum_le_sum fun k _ => hcost k) ?_
  rw [sum_comm]
  simp only [← sum_mul,ht,mul_assoc,← mul_sum,le_refl]

variable {V E J : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype J]
    {g : E → V × V} {u : V} {r : Fin 4 → E} {w : E → ℝ} {c : (E → Bool) → ℝ}
    {ρ : ℝ} {x : I → E → Bool} {H : I → Finset E} {q : J → ℝ}
    {y : J → E → Bool} {F : J → Finset E}

/-- A lower bound on the mean excess for a fixed test.
Vertex removal can change the total price and the lower bound. -/
structure TestFloor (g : E → V × V) (u : V) (r : Fin 4 → E) (s : Fin 4)
    (w : E → ℝ) (c : (E → Bool) → ℝ) (δ : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  lower : ∀ j y F, testRows g u r s j y F →
    3 * (δ + ∑ e, w e) ≤ ∑ k, (6 * (∑ d ∈ F k, w d) + c (y k))

theorem BalancedTest.floor (h : BalancedTest g u r s w c ρ p x H) :
    TestFloor g u r s w c (6 * ρ - 1) := by
  refine ⟨h.prices.1,fun j y F ht => ?_⟩
  rw [h.prices.2]
  linarith only [h.lower j y F ht]

theorem BalancedTest.root_mass (h : BalancedTest g u r s w c ρ p x H) :
    RootMass s p (fun i => cutState (x i ∘ r)) := by
  refine RootMass.of_select h.mass fun f => ?_
  obtain ⟨j,y,F,hy,hc⟩ := h.select (fun a _ => f (cutState (a ∘ r)))
  exact ⟨j,hy.1,by simpa only [hy.2.2.2] using hc⟩

/-- Choose a legal triple for a given distribution and charge. -/
theorem RootMass.select_test (hr : RootMass s q (fun i => cutState (y i ∘ r)))
    (hq : q ∈ stdSimplex ℝ J) (hy : ∀ j, Parity g (y j))
    (ha : ∀ j b, Away g u (color (y j) b ∪ F j)) (w : E → ℝ) (c : (E → Bool) → ℝ) :
    ∃ l z D, testRows g u r s l z D ∧
      (∑ k, (6 * (∑ e ∈ D k, w e) + c (z k))) ≤
        3 * (6 * (∑ j, q j * ∑ e ∈ F j, w e) + ∑ j, q j * c (y j)) := by
  let f (z : E → Bool) (D : Finset E) := 6 * (∑ e ∈ D, w e) + c z
  obtain ⟨b,_,ht,hb⟩ := hr.select hq (fun j => f (y j) (F j))
  obtain ⟨l,z,D,hz,hc⟩ := test_of_independent (x := y ∘ b) (H := F ∘ b)
    (fun _ => hy _) (fun _ => ha _) ht f
  refine ⟨l,z,D,hz,(hc.trans hb).trans ?_⟩
  simp only [f,mul_add,sum_add_distrib,mul_left_comm (q _) 6,← mul_sum,le_refl]

/-- The same price vector bounds any alternative distribution with
the prescribed root frequencies. The other state charges can change. -/
theorem TestFloor.alternative {δ : ℝ} (h : TestFloor g u r s w c δ)
    (hq : q ∈ stdSimplex ℝ J) (hy : ∀ j, Parity g (y j))
    (hr : RootMass s q (fun i => cutState (y i ∘ r)))
    (ha : ∀ j b, Away g u (color (y j) b ∪ F j)) :
    δ + (∑ e, w e) ≤ 6 * (∑ j, q j * ∑ e ∈ F j, w e) + ∑ j, q j * c (y j) := by
  obtain ⟨l,z,D,hz,hc⟩ := hr.select_test hq hy ha w c
  linarith only [(h.lower l z D hz).trans hc]

#print axioms RootMass.select
#print axioms BalancedTest.root_mass
#print axioms BalancedTest.floor
#print axioms TestFloor.alternative

end
end RailBridge.Paired
