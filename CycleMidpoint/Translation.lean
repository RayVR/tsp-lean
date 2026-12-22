import CycleMidpoint.Atomic
import FourFeasible
import PairCutReduction
import MarkedAtoms

/-!
# Rooted midpoints from balanced cycle perturbations

A balanced pair of edge sets changes one half-integral quartic point in two
opposite directions. The cut inequalities keep the two changed points feasible.
-/

namespace CycleMidpoint

open Finset FractionalCuts RailBridge RailBridge.Paired RailBridge.Uniform
open scoped BigOperators

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V}

/-- Give one edge two copies, one copy, or zero copies. -/
def copyWeight (A B : Finset E) (e : E) : ℝ :=
  1 + (if e ∈ A then 1 else 0) - if e ∈ B then 1 else 0

/-- The half-weight table from the selected edge-copy counts. -/
def copyPoint (g : E → V × V) (A B : Finset E) (u v : V) : ℝ :=
  (1 / 2) * ∑ e, copyWeight A B e * edgeInd (g e).1 (g e).2 u v

omit [Fintype E] in
private theorem copyWeight_nonneg {A B : Finset E} (hd : Disjoint A B) (e : E) :
    0 ≤ copyWeight A B e := by
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B
  · exact (disjoint_left.mp hd ha hb).elim
  · simp [copyWeight, ha, hb]
  · simp [copyWeight, ha, hb]
  · simp [copyWeight, ha, hb]

omit [Fintype E] in
private theorem copyWeight_swap (A B : Finset E) (e : E) :
    copyWeight A B e + copyWeight B A e = 2 := by
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [copyWeight, ha, hb] <;> norm_num

omit [Fintype V] in
private theorem copyPoint_symm (A B : Finset E) (u v : V) :
    copyPoint g A B u v = copyPoint g A B v u := by
  unfold copyPoint
  congr 1
  exact sum_congr rfl fun e _ => by rw [edgeInd_symm]

omit [Fintype V] in
private theorem copyPoint_diag (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A B : Finset E) (u : V) : copyPoint g A B u u = 0 := by
  unfold copyPoint
  rw [sum_eq_zero]
  · ring
  · intro e _
    rw [edgeInd_diag_zero (hl e), mul_zero]

omit [Fintype V] in
private theorem copyPoint_nonneg (hd : Disjoint A B) (u v : V) :
    0 ≤ copyPoint g A B u v := by
  exact mul_nonneg (by norm_num) (sum_nonneg fun e _ =>
    mul_nonneg (copyWeight_nonneg hd e) (edgeInd_nonneg _ _ _ _))

private theorem copyPoint_objective (A B : Finset E) (c : V → V → ℝ)
    (hc : ∀ i j, c i j = c j i) :
    objective c (copyPoint g A B) =
      (1 / 2) * ∑ e, copyWeight A B e * c (g e).1 (g e).2 := by
  rw [CutObjectives.objective_comm]
  change objective (fun u v => (1 / 2) * ∑ e,
    copyWeight A B e * edgeInd (g e).1 (g e).2 u v) c = _
  rw [CutObjectives.objective_mul c
    (fun u v => ∑ e, copyWeight A B e * edgeInd (g e).1 (g e).2 u v)]
  rw [CutObjectives.objective_sum c univ
    (fun e u v => copyWeight A B e * edgeInd (g e).1 (g e).2 u v)]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [CutObjectives.objective_mul c (edgeInd (g e).1 (g e).2),
    CutObjectives.objective_comm, FractionalCuts.objective_edgeInd hc]

private theorem copyPoint_cut (A B : Finset E) (U : Finset V) :
    cutWeight (copyPoint g A B) U = (1 / 2) * ∑ e ∈ border g U, copyWeight A B e := by
  have hs := copyPoint_symm (g := g) A B
  rw [← CutObjectives.objective_delta hs U,
    copyPoint_objective A B (CutObjectives.delta U) (CutObjectives.delta_symm U)]
  apply congrArg ((1 / 2 : ℝ) * ·)
  have hrhs : (∑ e ∈ border g U, copyWeight A B e) =
      ∑ e, if e ∈ border g U then copyWeight A B e else 0 := by
    unfold border
    rw [sum_filter]
    simp only [mem_filter, mem_univ, true_and]
  rw [hrhs]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ border g U
  · have hd : CutObjectives.delta U (g e).1 (g e).2 = 1 := by
      rw [mem_border] at he
      unfold CutObjectives.delta
      by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U <;> simp_all
    rw [hd, if_pos he]
    ring
  · have hd : CutObjectives.delta U (g e).1 (g e).2 = 0 := by
      rw [mem_border] at he
      unfold CutObjectives.delta
      by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U <;> simp_all
    rw [hd, if_neg he]
    ring

omit [Fintype V] [DecidableEq E] in
private theorem border_singleton_eq_star (v : V) :
    border g {v} = RailBridge.Paired.star g v := by
  ext e
  simp only [mem_border, mem_singleton, RailBridge.Paired.star, mem_filter, mem_univ, true_and]
  by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v <;> simp [h1, h2]

omit [Fintype E] in
private theorem sum_copyWeight (A B D : Finset E) :
    (∑ e ∈ D, copyWeight A B e) =
      D.card + (A ∩ D).card - (B ∩ D).card := by
  unfold copyWeight
  simp_rw [sum_sub_distrib, sum_add_distrib]
  rw [sum_const, nsmul_eq_mul, mul_one]
  have hA : (∑ e ∈ D, if e ∈ A then (1 : ℝ) else 0) = (A ∩ D).card := by
    simp [← card_filter, filter_mem_eq_inter, inter_comm]
  have hB : (∑ e ∈ D, if e ∈ B then (1 : ℝ) else 0) = (B ∩ D).card := by
    simp [← card_filter, filter_mem_eq_inter, inter_comm]
  rw [hA, hB]

private theorem copyPoint_row (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A B : Finset E} (hbal : ∀ v,
      (A ∩ RailBridge.Paired.star g v).card = (B ∩ RailBridge.Paired.star g v).card)
    (v : V) : ∑ w, copyPoint g A B v w = 2 := by
  have hcut := copyPoint_cut (g := g) A B {v}
  rw [border_singleton_eq_star, sum_copyWeight, hq.degree, hbal] at hcut
  have hdiag := copyPoint_diag (g := g) hl A B v
  unfold cutWeight crossWeight at hcut
  rw [sum_singleton] at hcut
  rw [← sum_add_sum_compl {v}, sum_singleton, hdiag, zero_add, hcut]
  norm_num

omit [Fintype V] in
private theorem edge_unique_of_simple_stars
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w →
      (RailBridge.Paired.star g v ∩ RailBridge.Paired.star g w).card ≤ 1)
    (e f : E)
    (hends : ((g e).1 = (g f).1 ∧ (g e).2 = (g f).2) ∨
      ((g e).1 = (g f).2 ∧ (g e).2 = (g f).1)) : e = f := by
  by_contra hef
  let u := (g e).1
  let v := (g e).2
  have huv : u ≠ v := hl e
  have heU : e ∈ RailBridge.Paired.star g u := by
    simp [RailBridge.Paired.star, u, v, huv, huv.symm]
  have heV : e ∈ RailBridge.Paired.star g v := by
    simp [RailBridge.Paired.star, u, v, huv, huv.symm]
  have hfU : f ∈ RailBridge.Paired.star g u := by
    rcases hends with h | h
    · simp [RailBridge.Paired.star, u, v, h.1.symm, h.2.symm, huv, huv.symm]
    · simp [RailBridge.Paired.star, u, v, h.1.symm, h.2.symm, huv, huv.symm]
  have hfV : f ∈ RailBridge.Paired.star g v := by
    rcases hends with h | h
    · simp [RailBridge.Paired.star, u, v, h.1.symm, h.2.symm, huv, huv.symm]
    · simp [RailBridge.Paired.star, u, v, h.1.symm, h.2.symm, huv, huv.symm]
  have hsub : ({e, f} : Finset E) ⊆
      RailBridge.Paired.star g u ∩ RailBridge.Paired.star g v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨heU, heV⟩
    · exact mem_inter.mpr ⟨hfU, hfV⟩
  have hc := card_le_card hsub
  rw [card_pair hef] at hc
  exact (not_le_of_gt (by decide : 1 < 2)) (hc.trans (hs u v huv))

omit [Fintype V] in
private theorem edgeInd_eq_indicator
    {p q : V} (hpq : p ≠ q) (i j : V) :
    edgeInd p q i j = if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0 := by
  by_cases h₁ : i = p ∧ j = q
  · rcases h₁ with ⟨rfl, rfl⟩
    simp [edgeInd, hpq, hpq.symm]
  · by_cases h₂ : i = q ∧ j = p
    · rcases h₂ with ⟨rfl, rfl⟩
      simp [edgeInd, hpq, hpq.symm]
    · simp [edgeInd, h₁, h₂]

omit [Fintype V] in
private theorem copyPoint_values
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w →
      (RailBridge.Paired.star g v ∩ RailBridge.Paired.star g w).card ≤ 1)
    {A B : Finset E} (hd : Disjoint A B) (i j : V) :
    copyPoint g A B i j = 0 ∨ copyPoint g A B i j = 1 / 2 ∨ copyPoint g A B i j = 1 := by
  let D : Finset E := univ.filter fun e =>
    (i = (g e).1 ∧ j = (g e).2) ∨ (i = (g e).2 ∧ j = (g e).1)
  have hcard : D.card ≤ 1 := by
    rw [card_le_one_iff]
    intro e f he hf
    exact edge_unique_of_simple_stars hl hs e f (by
      rcases (mem_filter.mp he).2 with he | he <;>
        rcases (mem_filter.mp hf).2 with hf | hf
      · exact .inl ⟨he.1.symm.trans hf.1, he.2.symm.trans hf.2⟩
      · exact .inr ⟨he.1.symm.trans hf.1, he.2.symm.trans hf.2⟩
      · exact .inr ⟨he.2.symm.trans hf.2, he.1.symm.trans hf.1⟩
      · exact .inl ⟨he.2.symm.trans hf.2, he.1.symm.trans hf.1⟩)
  have hsum : (∑ e, copyWeight A B e * edgeInd (g e).1 (g e).2 i j) =
      ∑ e ∈ D, copyWeight A B e := by
    simp_rw [edgeInd_eq_indicator (hl _)]
    unfold D
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    split <;> ring
  unfold copyPoint
  rw [hsum]
  have hc : D.card = 0 ∨ D.card = 1 := by omega
  rcases hc with hc | hc
  · have hD : D = ∅ := card_eq_zero.mp hc
    rw [hD]
    simp
  · obtain ⟨e, hD⟩ := card_eq_one.mp hc
    rw [hD]
    simp only [sum_singleton]
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B
    · exact (disjoint_left.mp hd ha hb).elim
    · exact .inr (.inr (by simp [copyWeight, ha, hb]; norm_num))
    · exact .inl (by simp [copyWeight, ha, hb])
    · exact .inr (.inl (by simp [copyWeight, ha, hb]))

omit [Fintype V] in
private theorem copyPoint_mean (A B : Finset E) (i j : V) :
    copyPoint g A B i j + copyPoint g B A i j = 2 * graphPoint 4 g i j := by
  unfold copyPoint graphPoint
  rw [← mul_add, ← sum_add_distrib]
  simp_rw [← add_mul, copyWeight_swap]
  rw [← Finset.mul_sum]
  ring

omit [Fintype V] in
private theorem copyPoint_root (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A B : Finset E} (hroot : Disjoint (A ∪ B) (RailBridge.Paired.star g r)) (j : V) :
    copyPoint g A B r j = graphPoint 4 g r j := by
  unfold copyPoint graphPoint
  norm_num
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ RailBridge.Paired.star g r
  · have hn : e ∉ A ∪ B := fun hab => disjoint_left.mp hroot hab he
    have hna : e ∉ A := fun ha => hn (mem_union_left B ha)
    have hnb : e ∉ B := fun hb => hn (mem_union_right A hb)
    simp [copyWeight, hna, hnb]
  · have hz : edgeInd (g e).1 (g e).2 r j = 0 := by
      unfold edgeInd
      unfold RailBridge.Paired.star at he
      by_cases h1 : r = (g e).1 ∧ j = (g e).2
      · exact (he (mem_filter.mpr ⟨mem_univ _, by
          simp [h1.1, h1.2, hl e, (hl e).symm]⟩)).elim
      by_cases h2 : r = (g e).2 ∧ j = (g e).1
      · exact (he (mem_filter.mpr ⟨mem_univ _, by
          simp [h2.1, h2.2, hl e, (hl e).symm]⟩)).elim
      simp [h1, h2]
    rw [hz, mul_zero]

private theorem copyPoint_feasible
    (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A B : Finset E} (hd : Disjoint A B)
    (hbal : ∀ v,
      (A ∩ RailBridge.Paired.star g v).card = (B ∩ RailBridge.Paired.star g v).card)
    (hcuts : ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card →
      4 + (B ∩ border g U).card ≤ (border g U).card + (A ∩ border g U).card) :
    SubtourFeasible (copyPoint g A B) := by
  have hrow := copyPoint_row hq hl hbal
  have hsym := copyPoint_symm (g := g) A B
  refine ⟨hsym, copyPoint_diag (g := g) hl A B, copyPoint_nonneg hd,
    TightChain.degree_eq_two_of_row_sum (copyPoint_diag (g := g) hl A B) hrow, ?_⟩
  intro U hUne hUproper
  by_cases hUone : U.card = 1
  · obtain ⟨v, rfl⟩ := card_eq_one.mp hUone
    exact (TightChain.degree_eq_two_of_row_sum
      (copyPoint_diag (g := g) hl A B) hrow v).ge
  by_cases hUcone : Uᶜ.card = 1
  · obtain ⟨v, hv⟩ := card_eq_one.mp hUcone
    rw [← cutWeight_compl hsym U, hv]
    exact (TightChain.degree_eq_two_of_row_sum
      (copyPoint_diag (g := g) hl A B) hrow v).ge
  have hUcard : 2 ≤ U.card := by
    have := hUne.card_pos
    omega
  have hUccard : 2 ≤ Uᶜ.card := by
    have hUcne : Uᶜ.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      apply hUproper
      ext v
      have hv : v ∉ Uᶜ := by rw [h]; simp
      simpa using hv
    have := hUcne.card_pos
    omega
  rw [copyPoint_cut, sum_copyWeight]
  have hc := hcuts U hUcard hUccard
  have hc' : (4 : ℝ) + (B ∩ border g U).card ≤
      (border g U).card + (A ∩ border g U).card := by exact_mod_cast hc
  linarith

omit [Fintype V] in
private theorem edgeInd_at_edge
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w →
      (RailBridge.Paired.star g v ∩ RailBridge.Paired.star g w).card ≤ 1)
    (e f : E) :
    edgeInd (g f).1 (g f).2 (g e).1 (g e).2 = if f = e then 1 else 0 := by
  by_cases hfe : f = e
  · subst f
    simp [edgeInd, hl e, (hl e).symm]
  · rw [edgeInd_eq_indicator (hl f)]
    split
    · rename_i hends
      exfalso
      apply hfe
      exact edge_unique_of_simple_stars hl hs f e (by
        rcases hends with hends | hends
        · exact .inl ⟨hends.1.symm, hends.2.symm⟩
        · exact .inr ⟨hends.2.symm, hends.1.symm⟩)
    · simp [hfe]

omit [Fintype V] in
private theorem copyPoint_at_edge
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v w : V, v ≠ w →
      (RailBridge.Paired.star g v ∩ RailBridge.Paired.star g w).card ≤ 1)
    (A B : Finset E) (e : E) :
    copyPoint g A B (g e).1 (g e).2 = (1 / 2) * copyWeight A B e := by
  unfold copyPoint
  simp_rw [edgeInd_at_edge hl hs e]
  simp

/-- Balanced cycle perturbations give the rooted midpoint needed by the shore lift. -/
theorem rooted_midpoint
    (W : Type) [Fintype W] [DecidableEq W] (y : W → W → ℝ) (r : W)
    (hy : SubtourFeasible y) (hyhalf : ∀ i j, y i j = 0 ∨ y i j = 1 / 2)
    (hycuts : ∀ A : Finset W, 2 ≤ A.card → 2 ≤ Aᶜ.card → 3 ≤ cutWeight y A) :
    ∃ a b : W → W → ℝ,
      SubtourFeasible a ∧ SubtourFeasible b ∧
      (∀ i j, a i j = 0 ∨ a i j = 1 / 2 ∨ a i j = 1) ∧
      (∀ i j, b i j = 0 ∨ b i j = 1 / 2 ∨ b i j = 1) ∧
      (∀ i j, a i j + b i j = 2 * y i j) ∧
      (∀ j, a r j = y r j) ∧ a ≠ b := by
  have hcard : 4 ≤ Fintype.card W := by
    have hub : ∀ j, y r j ≤ 1 / 2 := by
      intro j
      rcases hyhalf r j with h | h
      · rw [h]
        norm_num
      · rw [h]
    have hsum := sum_le_sum fun j (_ : j ∈ univ) => hub j
    rw [hy.row_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
    norm_num at hsum
    have hreal : (4 : ℝ) ≤ Fintype.card W := by linarith
    exact_mod_cast hreal
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hh : ∀ i j, ∃ m : ℕ, 2 * y i j = (m : ℝ) := by
    intro i j
    rcases hyhalf i j with h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
  obtain ⟨D, _, G, hq, hl, hrepr⟩ := half_quartic hy hh
  letI : DecidableEq D := Classical.decEq D
  have hSix : SixCuts G := by
    intro U hU hUc
    have hc := hycuts U hU hUc
    rw [hrepr, graphPoint_cut] at hc
    norm_num at hc
    have hreal : (6 : ℝ) ≤ boundary G (fun v => decide (v ∈ U)) := by
      linarith
    exact_mod_cast hreal
  have hs := SixCuts.simple hq hSix hcard
  have hborder : ∀ U : Finset W, 2 ≤ U.card → 2 ≤ Uᶜ.card →
      6 ≤ (border G U).card := by
    intro U hU hUc
    rw [RailBridge.Uniform.card_border_eq_boundary]
    exact hSix U hU hUc
  obtain ⟨A, B, hd, hA, hroot, hbal, hcuts⟩ :=
    rooted_change G r hq hl hs hborder
  refine ⟨copyPoint G A B, copyPoint G B A,
    copyPoint_feasible hq hl hd hbal ?_,
    copyPoint_feasible hq hl hd.symm (fun v => (hbal v).symm) ?_,
    copyPoint_values hl hs hd, copyPoint_values hl hs hd.symm,
    ?_, ?_, ?_⟩
  · intro U hU hUc
    exact (hcuts U hU hUc).2
  · intro U hU hUc
    exact (hcuts U hU hUc).1
  · intro i j
    rw [copyPoint_mean, ← hrepr]
  · intro j
    rw [copyPoint_root hl hroot, ← hrepr]
  · intro hab
    obtain ⟨e, heA⟩ := hA
    have heB : e ∉ B := fun heB => disjoint_left.mp hd heA heB
    have hvalue := congrFun (congrFun hab (G e).1) (G e).2
    rw [copyPoint_at_edge hl hs, copyPoint_at_edge hl hs] at hvalue
    simp [copyWeight, heA, heB] at hvalue

#print axioms rooted_midpoint

end
end CycleMidpoint
