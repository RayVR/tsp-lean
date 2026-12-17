import MetricCliqueTrees
import SharpCombCost

/-!
# Strength of all comb inequalities with the degree equations

Use the same mixture for all combs with m or more teeth. The upper
bound applies to each symmetric metric and each feasible subtour point.
For odd m the two rows with m columns attain the bound.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The subtour relaxation with each comb that has m or more teeth. -/
def CombFeasible (m : ℕ) (x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧
  ∀ H : Finset V, ∀ teeth : Finset (Finset V), 3 ≤ teeth.card → Odd teeth.card →
    m ≤ teeth.card → (∀ A ∈ teeth, ∀ B ∈ teeth, A ≠ B → Disjoint A B) →
    (∀ A ∈ teeth, (A ∩ H).Nonempty ∧ (A ∩ Hᶜ).Nonempty) →
    3 * (teeth.card : ℝ) + 1 ≤ cutWeight x H + ∑ A ∈ teeth, cutWeight x A

/-- Each comb is a clique tree with a single handle. -/
theorem comb_tree (H : Finset V) (G : Finset (Finset V)) (hsize : 3 ≤ G.card)
    (ho : Odd G.card) (hd : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B)
    (ht : ∀ A ∈ G, (A ∩ H).Nonempty ∧ (A ∩ Hᶜ).Nonempty) :
    CliqueTree {H} G := by
  have he : hits G H = G := filter_true_of_mem fun A ha => by
    rw [inter_comm]
    exact (ht A ha).1
  refine ⟨singleton_nonempty _,?_,hd,?_,?_,?_,?_,?_⟩
  · simp
  · intro A ha
    simpa [covered] using (ht A ha).2
  · intro A ha
    exact ⟨H,mem_filter.mpr ⟨mem_singleton_self _,(ht A ha).1⟩⟩
  · intro K hk
    rw [mem_singleton.mp hk,he]
    exact ⟨hsize,ho⟩
  · simp [he,add_comm]
  · intro f g h K hk A ha
    rw [mem_singleton.mp hk]
    exact h H (mem_singleton_self _) A ha (by rw [inter_comm]; exact (ht A ha).1)

/-- A single solution satisfies the full family of comb inequalities. -/
theorem metric_combs {m : ℕ} (hm : 3 ≤ m)
    {c x : V → V → ℝ} (cs : ∀ a b, c a b = c b a)
    (ct : ∀ a b d, c a d ≤ c a b + c b d) (hx : SubtourFeasible x) :
    ∃ y, CombFeasible m y ∧ objective c y ≤ (1 + 1/(3*(m : ℝ))) * objective c x := by
  have hm' : 3 ≤ (m : ℝ) := by exact_mod_cast hm
  have hr : 1/(3*(m : ℝ)) ≤ 1/7 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hp : ∀ h t : ℕ, 1 ≤ h → 2*h+1 ≤ t → (h = 1 ∧ m ≤ t) →
      (h : ℝ) ≤ 1/(3*(m : ℝ)) * (3 * (t : ℝ) + h - 1) := by
    rintro _ t _ _ ⟨rfl,ht⟩
    have hmt : (m : ℝ) ≤ t := by exact_mod_cast ht
    have hu : 1 / (3 * (m : ℝ)) * (3 * (m : ℝ)) = 1 := one_div_mul_cancel (by linarith)
    push_cast
    exact hu.ge.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  obtain ⟨y,hy,hcost⟩ := metric_trees (P := fun h t => h = 1 ∧ m ≤ t)
    (by positivity) hr hp cs ct hx
  refine ⟨y,⟨hy.1,?_⟩,hcost⟩
  intro H teeth hn ho hmt hd ht
  have he := hy.2 _ _ (comb_tree H teeth hn ho hd ht) ⟨card_singleton H,hmt⟩
  rw [card_singleton,sum_singleton,Nat.cast_one] at he
  linarith


/-- With two rows and m columns, one comb forces the full increase. -/
theorem comb_lower {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    {y : Fin m × Bool → Fin m × Bool → ℝ} (hy : CombFeasible m y) :
    3 * (m : ℝ) + 1 ≤ objective sharpCost y := by
  let f := CombGap.column (I := Fin m)
  let teeth := univ.image f
  have hcol (i : Fin m) (b : Bool) : (i,b) ∈ f i := by simp [f]
  have hinj : Function.Injective f := by
    intro i j he
    have hj : (i,true) ∈ f j := he ▸ hcol i true
    exact CombGap.in_column.mp hj
  have hcard : teeth.card = m := by simp [teeth,card_image_of_injective _ hinj]
  have hd : ∀ A ∈ teeth, ∀ B ∈ teeth, A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun _ hi hj => hne (congrArg f
      ((CombGap.in_column.mp hi).symm.trans (CombGap.in_column.mp hj)))
  have ht : ∀ A ∈ teeth, (A ∩ sharpHandle).Nonempty ∧ (A ∩ sharpHandleᶜ).Nonempty := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact ⟨⟨(i,true), mem_inter.mpr ⟨hcol i true, by simp [sharpHandle]⟩⟩,
      ⟨(i,false), mem_inter.mpr ⟨hcol i false, by simp [sharpHandle]⟩⟩⟩
  have he := hy.2 sharpHandle teeth (by omega) (hcard.symm ▸ ho) (by omega) hd ht
  rw [hcard] at he
  unfold teeth at he
  rw [sum_image hinj.injOn] at he
  rw [sharp_price hy.1.symm]
  exact he

/-- The two optima are attained on the same metric, for each odd m of three or more. -/
theorem metric_combs_sharp {m : ℕ} (hm : 3 ≤ m) (ho : Odd m) :
    let c := sharpCost (I := Fin m)
    IsLPOptimum c CombGap.point ∧ objective c CombGap.point = 3 * (m : ℝ) ∧
    IsLeast {p : ℝ | ∃ y, CombFeasible m y ∧ objective c y = p} (3 * (m : ℝ) + 1) := by
  haveI : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have he : objective (sharpCost (I := Fin m)) CombGap.point = 3 * (m : ℝ) := by
    simpa using (sharp_point (I := Fin m))
  have hs := (sharp_metric (I := Fin m)).2.2
  have hp : 0 < 3 * (m : ℝ) := by
    have : 0 < m := by omega
    positivity
  have ha : (1 + 1 / (3 * (m : ℝ))) * (3 * (m : ℝ)) = 3 * (m : ℝ) + 1 := by
    rw [add_mul,one_mul,one_div_mul_cancel hp.ne']
  have hb : 0 < 1 + 1 / (3 * (m : ℝ)) := by positivity
  refine ⟨⟨CombGap.feasible,?_⟩,he,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,hcost⟩ := metric_combs hm hs.1 hs.2 hz
    rw [he]
    apply le_of_mul_le_mul_left _ hb
    rw [ha]
    exact (comb_lower hm ho hy).trans hcost
  · obtain ⟨y,hy,hcost⟩ := metric_combs hm hs.1 hs.2 CombGap.feasible
    rw [he,ha] at hcost
    exact ⟨y,hy,le_antisymm hcost (comb_lower hm ho hy)⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact comb_lower hm ho hy

#print axioms metric_combs
#print axioms metric_combs_sharp
end
end FractionalCuts
