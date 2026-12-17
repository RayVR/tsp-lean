import LaminarHeights
import TreeOrder
import PrismPoint
import PrismTour

namespace PrismGap
open TreeBalance TreeBalance.BinTree Finset CutObjectives LaminarHeights
open PrismPoint SelectedCutTours FractionalCuts TSPRealTours TourDecomposition

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- All proper subtrees of the expanded binary tree. -/
def family (t : BinTree I) : Finset (Finset (V I)) :=
  t.prismExpand.subtrees.erase univ

/-- Each blue handle adds a unit cost across its boundary. -/
noncomputable def bias (u v : V I) : ℝ :=
  ∑ i : I, delta (blueHandle i) u v

/-- The same costs apply to tours, the LP, and the ultrametric certificate. -/
noncomputable def cost (t : BinTree I) (u v : V I) : ℝ :=
  treeCost (family t) u v + bias u v

theorem bias_eq (u v : V I) : bias u v =
    if u.1 = v.1 then (if u.2.2 = v.2.2 then 0 else 1)
    else (if u.2.2 then 1 else 0) + (if v.2.2 then 1 else 0) := by
  unfold bias
  by_cases h : u.1 = v.1
  · rw [if_pos h,sum_eq_single v.1]
    · cases hu : u.2.2 <;> cases hv : v.2.2 <;> simp [delta,h,hu,hv]
    · intro j _ hj
      simp [delta,h,Ne.symm hj]
    · simp
  rw [if_neg h]
  calc
    _ = ∑ i : I, ((if i = u.1 then (if u.2.2 then (1:ℝ) else 0) else 0) +
                   (if i = v.1 then (if v.2.2 then 1 else 0) else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hu : i = u.1
      · cases he : u.2.2 <;> simp [hu,delta,he,h,Ne.symm h]
      by_cases hv : i = v.1
      · cases he : v.2.2 <;> simp [hv,delta,he,h,Ne.symm h]
      simp [delta,hu,hv,Ne.symm hu,Ne.symm hv]
    _ = _ := by simp [sum_add_distrib]

theorem residual (t : BinTree I) (u v : V I) :
    treeCost (family t) u v ≤ cost t u v ∧ cost t u v ≤ treeCost (family t) u v + 2 := by
  unfold cost
  rw [bias_eq]
  split_ifs <;> constructor <;> linarith

theorem symm (t : BinTree I) (u v : V I) : cost t u v = cost t v u := by
  simp only [cost,treeCost_symm _ u v,bias,delta_symm _ u v]

private theorem laminar {t : BinTree I} (ht : t.DisjointSubtrees) :
    ∀ P ∈ family t, ∀ Q ∈ family t, P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q :=
  fun P hp Q hq => subtrees_laminar (prismExpand_disjointSubtrees ht)
    P (mem_erase.mp hp).2 Q (mem_erase.mp hq).2

private theorem proper (t : BinTree I) :
    ∀ P ∈ family t, P.Nonempty ∧ P ≠ univ := by
  intro P hp
  obtain ⟨hne,hsub⟩ := mem_erase.mp hp
  obtain ⟨_,mid,_,_,hm,hmem⟩ := exists_interval_of_mem_subtrees hsub
  cases mid with
  | nil => exact (hm rfl).elim
  | cons x _ => exact ⟨⟨x,(hmem x).mp (by simp)⟩,hne⟩

/-- Each optimal tour crosses each proper subtree cut two times.
The result applies to all anchors. -/
theorem all_cuts {t : BinTree I} (ht : t.DisjointSubtrees)
    {r : V I} {l : List (V I)} (h : IsTour r l)
    (ho : ∀ m, IsTour r m → pathCost (cost t) r l r ≤ pathCost (cost t) r m r) :
    ∀ P ∈ family t, crossing (fun v => decide (v ∈ P)) r l r = 2 :=
  certified _ (laminar ht) (proper t) _ (symm t) (residual t) h ho

theorem triangle {t : BinTree I} (ht : t.DisjointSubtrees) (u v w : V I) :
    cost t u w ≤ cost t u v + cost t v w := by
  have hb : bias u w ≤ bias u v + bias v w := by
    unfold bias
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => delta_triangle _ _ _ _
  have hu : treeCost (family t) u w ≤ treeCost (family t) u v + treeCost (family t) v w :=
    (strong _ (laminar ht) u v w).trans (max_le
      (le_add_of_nonneg_right (treeCost_nonneg _ _ _)) (le_add_of_nonneg_left (treeCost_nonneg _ _ _)))
  unfold cost
  linarith

@[simp] theorem self (t : BinTree I) (u : V I) : cost t u u = 0 := by
  simp [cost,bias_eq]

theorem positive {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ)
    {u v : V I} (h : u ≠ v) : 0 < cost t u v := by
  have he : {v} ∈ family t := by
    refine mem_erase.mpr ⟨?_,singleton_mem_subtrees (by rw [prismExpand_leaves_univ hc]; simp)⟩
    intro e
    exact h (mem_singleton.mp (show u ∈ ({v} : Finset (V I)) by rw [e]; simp))
  have ha := across _ (laminar ht) he (show u ∉ ({v} : Finset (V I)) by simp [h])
    (mem_singleton_self v)
  have hi := inside (family t) {v} (mem_singleton_self v) (mem_singleton_self v)
  rw [treeCost_self] at hi
  linarith [(residual t u v).1]

/-- The minimum tree cost includes the contribution of all leaf padding. -/
noncomputable def baseline (t : BinTree I) : ℝ :=
  6 * ((family t).card + ∑ v : V I, (padding (family t) v : ℝ))

/-- Total cut weight above the subtour lower bounds. -/
noncomputable def excess (t : BinTree I) (y : V I → V I → ℝ) : ℝ :=
  ∑ P ∈ family t, (cutWeight y P - 2)

private theorem objective_eq (t : BinTree I) {y : V I → V I → ℝ} (hy : SubtourFeasible y) :
    objective (cost t) y = baseline t + 3 * excess t y + ∑ i : I, cutWeight y (blueHandle i) := by
  unfold cost bias
  rw [objective_add,objective_treeCost _ hy,objective_sum]
  simp only [objective_delta hy.symm,excess,sum_sub_distrib,sum_const,nsmul_eq_mul,baseline]
  ring

private theorem excess_nonneg (t : BinTree I) {y : V I → V I → ℝ} (hy : SubtourFeasible y) :
    0 ≤ excess t y :=
  sum_nonneg fun _ hp => sub_nonneg.mpr (hy.subtour _ (proper t _ hp).1 (proper t _ hp).2)

private theorem teeth_le {t : BinTree I} (hc : t.leaves = univ)
    {y : V I → V I → ℝ} (hy : SubtourFeasible y) :
    (∑ i : I, ∑ j : Fin 3, cutWeight y (column i j)) ≤
      6 * (Fintype.card I : ℝ) + excess t y := by
  let f : I × Fin 3 → Finset (V I) := fun p => column p.1 p.2
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have hv : (i,j,false) ∈ column k l := by
      change (i,j,false) ∈ f (k,l)
      rw [← he]
      simp [f]
    exact Prod.ext (mem_column.mp hv).1 (mem_column.mp hv).2
  have hs : univ.image f ⊆ family t := by
    intro P hp
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    exact mem_erase.mpr ⟨(isTightCut_column 1 i j).2.1,
      (mem_prismExpand_subtrees hc _).mpr (.inr (.inl ⟨i,j,rfl⟩))⟩
  have he : ∑ P ∈ univ.image f, (cutWeight y P - 2) ≤ excess t y :=
    sum_le_sum_of_subset_of_nonneg hs fun P hp _ =>
      sub_nonneg.mpr (hy.subtour _ (proper t _ hp).1 (proper t _ hp).2)
  rw [sum_image hi.injOn,Fintype.sum_prod_type] at he
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at he
  linarith

private theorem tooth_cost (u v : V I) :
    (∑ i : I, ∑ j : Fin 3, delta (column i j) u v) =
      if (u.1,u.2.1) = (v.1,v.2.1) then 0 else 2 := by
  let p := (u.1,u.2.1)
  let q := (v.1,v.2.1)
  let f := fun a : I × Fin 3 => delta (column a.1 a.2) u v
  change (∑ i, ∑ j, f (i,j)) = if p = q then 0 else 2
  rw [← Fintype.sum_prod_type]
  have hf (a : I × Fin 3) : f a = if decide (p = a) ≠ decide (q = a) then 1 else 0 := by
    simp [f,delta,Prod.ext_iff,p,q]
  by_cases h : p = q
  · simp [hf,h]
  calc
    _ = ∑ a, ((if p = a then (1:ℝ) else 0) + (if q = a then 1 else 0)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [hf]
      by_cases hp : p = a
      · simp [← hp,Ne.symm h]
      by_cases hq : q = a <;> simp [hp,hq]
    _ = _ := by norm_num [sum_add_distrib,h]

/-- Each unit of a degree contributes to a handle or to a tooth. -/
private theorem degree_bound {y : V I → V I → ℝ} (hy : SubtourFeasible y) :
    12 * (Fintype.card I : ℝ) ≤
      2 * (∑ i : I, cutWeight y (blueHandle i)) + ∑ i : I, ∑ j : Fin 3, cutWeight y (column i j) := by
  let c := fun u v : V I => 2 * bias u v + ∑ i : I, ∑ j : Fin 3, delta (column i j) u v
  have h (u v : V I) (hne : u ≠ v) : 2 ≤ c u v := by
    dsimp only [c]
    rw [tooth_cost]
    split
    · rename_i he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      have hn : u.2.2 ≠ v.2.2 := fun h => hne (Prod.ext h₁ (Prod.ext h₂ h))
      norm_num [bias_eq,h₁,hn]
    · have hb : 0 ≤ bias u v := sum_nonneg fun _ _ => delta_nonneg _ _ _
      linarith
  have he : objective c y =
      2 * (∑ i : I, cutWeight y (blueHandle i)) + ∑ i : I, ∑ j : Fin 3, cutWeight y (column i j) := by
    unfold c bias
    rw [objective_add,objective_mul,objective_sum,objective_sum]
    simp only [objective_sum,objective_delta hy.symm]
  rw [← he]
  calc
    _ = (1/2 : ℝ) * ∑ u, ∑ v, 2 * y u v := by
      simp [← mul_sum,hy.row_sum,V,Fintype.card_prod]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun u _ => sum_le_sum fun v _ => by
        by_cases huv : u = v
        · simp [huv,hy.diag_zero]
        exact mul_le_mul_of_nonneg_right (h u v huv) (hy.nonneg u v)

theorem lp_lower {t : BinTree I} (hc : t.leaves = univ) {y : V I → V I → ℝ}
    (hy : SubtourFeasible y) :
    baseline t + 3 * (Fintype.card I : ℝ) + 2 * excess t y ≤ objective (cost t) y := by
  rw [objective_eq _ hy]
  linarith only [degree_bound hy,teeth_le hc hy,excess_nonneg t hy]

/-- Parity adds a unit to the lower bound for each integral prism. -/
theorem tour_lower {t : BinTree I} (hc : t.leaves = univ)
    {r : V I} {l : List (V I)} (h : IsTour r l) :
    baseline t + 4 * (Fintype.card I : ℝ) ≤ pathCost (cost t) r l r := by
  letI : Nonempty I := ⟨r.1⟩
  obtain ⟨y,hy,hcut,hcost⟩ := tour_point h
  have hcmb : 10 * (Fintype.card I : ℝ) ≤
      (∑ i, cutWeight y (blueHandle i)) + ∑ i, ∑ j, cutWeight y (column i j) := by
    rw [← sum_add_distrib]
    simp only [hcut,mem_blueHandle,mem_column]
    exact_mod_cast PrismTour.sum_comb_bound h
  rw [← hcost _ (symm t),objective_eq _ hy]
  linarith only [hcmb,teeth_le hc hy,excess_nonneg t hy]

private theorem tight_cost {t : BinTree I} (hc : t.leaves = univ)
    {y : V I → V I → ℝ} (hy : SubtourFeasible y)
    (ht : ∀ i j, cutWeight y (column i j) = 2)
    (hab : ∀ i, cutWeight y (abColumns i) = 2)
    (hb : ∀ P ∈ t.subtrees, P ≠ univ → cutWeight y (blockUnion P) = 2)
    (d : ℝ) (hh : ∀ i, cutWeight y (blueHandle i) = d) :
    objective (cost t) y = baseline t + d * Fintype.card I := by
  have he : excess t y = 0 := by
    apply sum_eq_zero
    intro P hp
    apply sub_eq_zero.mpr
    obtain ⟨hne,hsub⟩ := mem_erase.mp hp
    rcases (mem_prismExpand_subtrees hc _).mp hsub with
      ⟨v,rfl⟩|⟨i,j,rfl⟩|⟨i,rfl⟩|⟨S,hs,rfl⟩
    · exact hy.degree_two v
    · exact ht i j
    · have he : (univ.filter (fun v : V I => v.1 = i ∧ v.2.1 ≠ 2)) = abColumns i := by
        ext ⟨a,b,c⟩
        fin_cases b <;> simp
      rw [he,hab]
    · apply hb S hs
      intro hu
      exact hne (by simp [hu])
  rw [objective_eq _ hy,he]
  simp [hh,mul_comm]

/-- The fractional point and the integral tour use one order of the blocks. -/
theorem sharp {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ) :
    ∃ (σ : Equiv.Perm I) (r : I) (l : List I),
      IsLPOptimum (cost t) (x σ) ∧
      objective (cost t) (x σ) = baseline t + 3 * (Fintype.card I : ℝ) ∧
      IsTour (r,0,false) (PrismTour.expand r l) ∧
      pathCost (cost t) (r,0,false) (PrismTour.expand r l) (r,0,false) =
        baseline t + 4 * (Fintype.card I : ℝ) := by
  obtain ⟨r,l,h,hsub⟩ := exists_tour_crossing_two t ht hc
  letI : Nonempty I := ⟨r⟩
  obtain ⟨σ,_,hconn,hcount⟩ := exists_perm_of_isTour r l h
  have hx := subtourFeasible σ hconn
  have hval := tight_cost hc hx (cutWeight_column σ) (cutWeight_abColumns σ)
    (by
      intro P hp hne
      rw [cutWeight_blockUnion,hcount (fun v => decide (v ∈ P)),hsub P hp hne]
      norm_num) 3 (cutWeight_blueHandle σ)
  have he := PrismTour.isTour_expand h
  refine ⟨σ,r,l,⟨hx,?_⟩,hval,he,?_⟩
  · intro y hy
    rw [hval]
    linarith only [lp_lower hc hy,excess_nonneg t hy]
  obtain ⟨y,hy,hcut,hcost⟩ := tour_point he
  rw [← hcost _ (symm t)]
  refine tight_cost hc hy ?_ ?_ ?_ 4 ?_
  · intro i j
    simp only [hcut,mem_column,PrismTour.crossing_tooth_expand h,Nat.cast_ofNat]
  · intro i
    have heq : (fun v : V I => decide (v ∈ abColumns i)) =
        (fun v => decide (v.1 = i ∧ v.2.1 ≠ 2)) := by
      funext ⟨a,b,c⟩
      fin_cases b <;> simp
    rw [hcut,heq,PrismTour.crossing_ab_expand h]
    norm_num
  · intro P hp hne
    simp only [hcut,mem_blockUnion]
    rw [PrismTour.crossing_lifted_expand (fun i => decide (i ∈ P)),hsub P hp hne]
    norm_num
  · intro i
    simp only [hcut,mem_blueHandle,PrismTour.crossing_handle_expand h,Nat.cast_ofNat]

/-- The gap on this matrix is the number of prisms. All optimal tours satisfy
the full binary family. All optimal LP points give each of these cuts weight two. -/
theorem binary_gap {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ) :
    (∃ (y : V I → V I → ℝ) (r : V I) (l : List (V I)), IsLPOptimum (cost t) y ∧
      IsTour r l ∧ (∀ a m, IsTour a m → pathCost (cost t) r l r ≤ pathCost (cost t) a m a) ∧
      pathCost (cost t) r l r - objective (cost t) y = (Fintype.card I : ℝ)) ∧
    (∀ r l, IsTour r l → (∀ m, IsTour r m → pathCost (cost t) r l r ≤ pathCost (cost t) r m r) →
      ∀ P ∈ family t, crossing (fun v => decide (v ∈ P)) r l r = 2) ∧
    (∀ y, IsLPOptimum (cost t) y → ∀ P ∈ family t, cutWeight y P = 2) := by
  obtain ⟨σ,r,l,hopt,hlp,he,hval⟩ := sharp ht hc
  refine ⟨⟨x σ,_,_,hopt,he,fun a m h => hval.le.trans (tour_lower hc h),?_⟩,
    fun _ _ h ho => all_cuts ht h ho,?_⟩
  · rw [hval,hlp]
    ring
  intro y hy P hp
  have h := hy.2 _ hopt.1
  rw [hlp] at h
  have he0 : excess t y = 0 := by
    linarith only [h,lp_lower hc hy.1,excess_nonneg t hy.1]
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun Q hq => sub_nonneg.mpr (hy.1.subtour Q (proper t Q hq).1 (proper t Q hq).2))).mp he0 P hp)

#print axioms sharp
#print axioms tour_lower
#print axioms binary_gap
#print axioms all_cuts
#print axioms lp_lower
#print axioms positive
#print axioms triangle

end PrismGap
