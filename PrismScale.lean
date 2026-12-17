import PrismGap

namespace PrismScale

open TreeBalance TreeBalance.BinTree Finset CutObjectives LaminarHeights
open PrismPoint SelectedCutTours FractionalCuts TSPRealTours TourDecomposition
open PrismGap

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The scaled prism cost includes tree, tooth, AB-column, and handle terms. -/
noncomputable def cost (t : BinTree I) (ε β : ℝ) (u v : V I) : ℝ :=
  ε * treeCost (family t) u v +
    (∑ i : I, ∑ j : Fin 3, delta (column i j) u v) +
    β * (∑ i : I, delta (abColumns i) u v) + bias u v

theorem symm (t : BinTree I) (ε β : ℝ) (u v : V I) :
    cost t ε β u v = cost t ε β v u := by
  have hb : bias u v = bias v u := by
    unfold bias
    exact sum_congr rfl fun i _ => delta_symm _ _ _
  simp only [cost,treeCost_symm _ u v,delta_symm _ u v,hb]

@[simp] theorem self (t : BinTree I) (ε β : ℝ) (u : V I) :
    cost t ε β u u = 0 := by
  simp [cost,bias,delta]

theorem triangle {t : BinTree I} (ht : t.DisjointSubtrees)
    {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β) (u v w : V I) :
    cost t ε β u w ≤ cost t ε β u v + cost t ε β v w := by
  have htree : treeCost (family t) u w ≤
      treeCost (family t) u v + treeCost (family t) v w :=
    (strong _ (PrismGap.laminar ht) u v w).trans (max_le
      (le_add_of_nonneg_right (treeCost_nonneg _ _ _))
      (le_add_of_nonneg_left (treeCost_nonneg _ _ _)))
  have htooth : (∑ i : I, ∑ j : Fin 3, delta (column i j) u w) ≤
      (∑ i : I, ∑ j : Fin 3, delta (column i j) u v) +
      ∑ i : I, ∑ j : Fin 3, delta (column i j) v w := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun j _ => delta_triangle _ _ _ _
  have hab : (∑ i : I, delta (abColumns i) u w) ≤
      (∑ i : I, delta (abColumns i) u v) +
      ∑ i : I, delta (abColumns i) v w := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => delta_triangle _ _ _ _
  have hb : bias u w ≤ bias u v + bias v w := by
    unfold bias
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => delta_triangle _ _ _ _
  unfold cost
  nlinarith only [mul_le_mul_of_nonneg_left htree hε,
    mul_le_mul_of_nonneg_left hab hβ,htooth,hb]

theorem positive {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) {u v : V I} (huv : u ≠ v) :
    0 < cost t ε β u v := by
  have he : {v} ∈ family t := by
    refine mem_erase.mpr ⟨?_,singleton_mem_subtrees (by
      rw [prismExpand_leaves_univ hc]
      simp)⟩
    intro e
    exact huv (mem_singleton.mp (show u ∈ ({v} : Finset (V I)) by rw [e]; simp))
  have ha := across _ (PrismGap.laminar ht) he
    (show u ∉ ({v} : Finset (V I)) by simp [huv]) (mem_singleton_self v)
  have hi := inside (family t) {v} (mem_singleton_self v) (mem_singleton_self v)
  rw [treeCost_self] at hi
  have htree : 0 < treeCost (family t) u v := by linarith
  have htooth : 0 ≤ ∑ i : I, ∑ j : Fin 3, delta (column i j) u v :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => delta_nonneg _ _ _
  have hab : 0 ≤ ∑ i : I, delta (abColumns i) u v :=
    sum_nonneg fun _ _ => delta_nonneg _ _ _
  have hb : 0 ≤ bias u v := by
    unfold bias
    exact sum_nonneg fun _ _ => delta_nonneg _ _ _
  unfold cost
  nlinarith only [mul_pos hε htree,mul_nonneg hβ hab,htooth,hb]

/-- The objective is a sum of tree, tooth, AB-column, and handle terms. -/
theorem objective_eq (t : BinTree I) (ε β : ℝ) {y : V I → V I → ℝ}
    (hy : SubtourFeasible y) :
    objective (cost t ε β) y =
      ε * (baseline t + 3 * excess t y) +
      (∑ i : I, ∑ j : Fin 3, cutWeight y (column i j)) +
      β * (∑ i : I, cutWeight y (abColumns i)) +
      ∑ i : I, cutWeight y (blueHandle i) := by
  unfold cost bias
  rw [objective_add,objective_add,objective_add,objective_mul,
    objective_treeCost _ hy,objective_sum,objective_mul,objective_sum,objective_sum]
  simp only [objective_sum,objective_delta hy.symm,baseline,excess,
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

private theorem column_proper (i : I) (j : Fin 3) :
    (column i j).Nonempty ∧ column i j ≠ univ := by
  refine ⟨⟨(i,j,false),by simp⟩,fun h => ?_⟩
  have hm : (i,j + 1,false) ∈ column i j := by rw [h]; exact mem_univ _
  fin_cases j <;> simp at hm

private theorem abColumns_proper (i : I) :
    (abColumns i).Nonempty ∧ abColumns i ≠ univ := by
  refine ⟨⟨(i,0,false),by simp⟩,fun h => ?_⟩
  have hm : (i,2,false) ∈ abColumns i := by rw [h]; exact mem_univ _
  simp at hm

private theorem column_mem_family {t : BinTree I} (hc : t.leaves = univ)
    (i : I) (j : Fin 3) : column i j ∈ family t := by
  exact mem_erase.mpr ⟨(column_proper i j).2,
    (mem_prismExpand_subtrees hc _).mpr (.inr (.inl ⟨i,j,rfl⟩))⟩

private theorem abColumns_mem_family {t : BinTree I} (hc : t.leaves = univ)
    (i : I) : abColumns i ∈ family t := by
  have heq : abColumns i =
      univ.filter (fun v : V I => v.1 = i ∧ v.2.1 ≠ 2) := by
    ext ⟨a,b,c⟩
    fin_cases b <;> simp
  refine mem_erase.mpr ⟨(abColumns_proper i).2,?_⟩
  rw [heq]
  exact (mem_prismExpand_subtrees hc _).mpr (.inr (.inr (.inl ⟨i,rfl⟩)))

theorem teeth_lower {y : V I → V I → ℝ} (hy : SubtourFeasible y) :
    6 * (Fintype.card I : ℝ) ≤
      ∑ i : I, ∑ j : Fin 3, cutWeight y (column i j) := by
  calc
    _ = ∑ i : I, ∑ _j : Fin 3, (2:ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      hy.subtour _ (column_proper i j).1 (column_proper i j).2

theorem abColumns_lower {y : V I → V I → ℝ} (hy : SubtourFeasible y) :
    2 * (Fintype.card I : ℝ) ≤ ∑ i : I, cutWeight y (abColumns i) := by
  calc
    _ = ∑ _i : I, (2:ℝ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun i _ =>
      hy.subtour _ (abColumns_proper i).1 (abColumns_proper i).2

/-- The LP value has the scaled lower bound. -/
theorem lp_lower (t : BinTree I) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    {y : V I → V I → ℝ} (hy : SubtourFeasible y) :
    ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ) ≤
      objective (cost t ε β) y := by
  have hTH : 9 * (Fintype.card I : ℝ) ≤
      (∑ i : I, ∑ j : Fin 3, cutWeight y (column i j)) +
      ∑ i : I, cutWeight y (blueHandle i) := by
    linarith only [PrismGap.degree_bound hy,teeth_lower hy]
  have hAB := abColumns_lower hy
  have hβAB := mul_le_mul_of_nonneg_left hAB hβ
  have hεE : 0 ≤ ε * excess t y :=
    mul_nonneg hε.le (PrismGap.excess_nonneg t hy)
  rw [objective_eq _ _ _ hy]
  nlinarith only [hTH,hβAB,hεE]

/-- Each tour has the scaled lower bound. -/
theorem tour_lower (t : BinTree I) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    {r : V I} {l : List (V I)} (h : IsTour r l) :
    ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) ≤
      pathCost (cost t ε β) r l r := by
  letI : Nonempty I := ⟨r.1⟩
  obtain ⟨y,hy,hcut,hpath⟩ := tour_point h
  have hcomb : 10 * (Fintype.card I : ℝ) ≤
      (∑ i : I, cutWeight y (blueHandle i)) +
      ∑ i : I, ∑ j : Fin 3, cutWeight y (column i j) := by
    rw [← sum_add_distrib]
    simp only [hcut,mem_blueHandle,mem_column]
    exact_mod_cast PrismTour.sum_comb_bound h
  have hAB := abColumns_lower hy
  have hβAB := mul_le_mul_of_nonneg_left hAB hβ
  have hεE : 0 ≤ ε * excess t y :=
    mul_nonneg hε.le (PrismGap.excess_nonneg t hy)
  rw [← hpath _ (symm t ε β),objective_eq _ _ _ hy]
  nlinarith only [hcomb,hβAB,hεE]

private theorem excess_eq_zero_of_family (t : BinTree I) {y : V I → V I → ℝ}
    (hfamily : ∀ P ∈ family t, cutWeight y P = 2) : excess t y = 0 := by
  unfold excess
  apply sum_eq_zero
  intro P hP
  rw [hfamily P hP]
  norm_num

private theorem tight_objective (t : BinTree I) (ε β d : ℝ)
    {y : V I → V I → ℝ} (hy : SubtourFeasible y)
    (hfamily : ∀ P ∈ family t, cutWeight y P = 2)
    (hteeth : ∀ i j, cutWeight y (column i j) = 2)
    (hab : ∀ i, cutWeight y (abColumns i) = 2)
    (hhandle : (∑ i : I, cutWeight y (blueHandle i)) =
      d * (Fintype.card I : ℝ)) :
    objective (cost t ε β) y =
      ε * baseline t + (6 + 2 * β + d) * (Fintype.card I : ℝ) := by
  have he := excess_eq_zero_of_family t hfamily
  rw [objective_eq _ _ _ hy,he]
  simp only [mul_zero,add_zero,hteeth,hab,hhandle]
  simp
  ring

/-- The two scaled lower bounds have a fractional point and a tour as witnesses. -/
theorem sharp {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) :
    ∃ (σ : Equiv.Perm I) (r : I) (l : List I),
      IsLPOptimum (cost t ε β) (x σ) ∧
      objective (cost t ε β) (x σ) =
        ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ) ∧
      IsTour (r,0,false) (PrismTour.expand r l) ∧
      pathCost (cost t ε β) (r,0,false) (PrismTour.expand r l) (r,0,false) =
        ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) := by
  obtain ⟨σ,r,l,hopt,hLP,hTour,hTourValue⟩ := PrismGap.sharp ht hc
  have hfamilyLP : ∀ P ∈ family t, cutWeight (x σ) P = 2 :=
    (PrismGap.binary_gap ht hc).2.2 (x σ) hopt
  have heLP := excess_eq_zero_of_family t hfamilyLP
  have hhandleLP : (∑ i : I, cutWeight (x σ) (blueHandle i)) =
      3 * (Fintype.card I : ℝ) := by
    have ho := PrismGap.objective_eq t hopt.1
    rw [hLP,heLP] at ho
    linarith
  have hScaledLP := tight_objective t ε β 3 hopt.1 hfamilyLP
    (cutWeight_column σ) (cutWeight_abColumns σ) hhandleLP
  have hScaledLP' : objective (cost t ε β) (x σ) =
      ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ) := by
    rw [hScaledLP]
    ring
  have hNewOpt : IsLPOptimum (cost t ε β) (x σ) := by
    refine ⟨hopt.1,?_⟩
    intro y hy
    rw [hScaledLP']
    exact lp_lower t hε hβ hy
  have hOrigTourOpt : ∀ m, IsTour (r,0,false) m →
      pathCost (PrismGap.cost t) (r,0,false) (PrismTour.expand r l) (r,0,false) ≤
        pathCost (PrismGap.cost t) (r,0,false) m (r,0,false) :=
    fun m hm => hTourValue.le.trans (PrismGap.tour_lower hc hm)
  have hfamilyTour := (PrismGap.binary_gap ht hc).2.1
    (r,0,false) (PrismTour.expand r l) hTour hOrigTourOpt
  letI : Nonempty I := ⟨r⟩
  obtain ⟨y,hy,hcut,hpath⟩ := tour_point hTour
  have hfamilyY : ∀ P ∈ family t, cutWeight y P = 2 := by
    intro P hP
    rw [hcut,hfamilyTour P hP]
    norm_num
  have heTour := excess_eq_zero_of_family t hfamilyY
  have hOrigObjective : objective (PrismGap.cost t) y =
      baseline t + 4 * (Fintype.card I : ℝ) := by
    rw [hpath _ (PrismGap.symm t),hTourValue]
  have hhandleTour : (∑ i : I, cutWeight y (blueHandle i)) =
      4 * (Fintype.card I : ℝ) := by
    have ho := PrismGap.objective_eq t hy
    rw [hOrigObjective,heTour] at ho
    linarith
  have hteeth : ∀ i j, cutWeight y (column i j) = 2 := by
    intro i j
    exact hfamilyY _ (column_mem_family hc i j)
  have hab : ∀ i, cutWeight y (abColumns i) = 2 := by
    intro i
    exact hfamilyY _ (abColumns_mem_family hc i)
  have hScaledTour := tight_objective t ε β 4 hy hfamilyY hteeth hab hhandleTour
  have hScaledTour' : objective (cost t ε β) y =
      ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) := by
    rw [hScaledTour]
    ring
  have hNewTourValue : pathCost (cost t ε β) (r,0,false)
      (PrismTour.expand r l) (r,0,false) =
      ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) := by
    rw [← hpath _ (symm t ε β),hScaledTour']
  exact ⟨σ,r,l,hNewOpt,hScaledLP',hTour,hNewTourValue⟩

/-- The LP and tour bounds are correct and have explicit witnesses. -/
theorem exact_optima {t : BinTree I} (ht : t.DisjointSubtrees) (hc : t.leaves = univ)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) :
    (∃ y : V I → V I → ℝ,
      IsLPOptimum (cost t ε β) y ∧
      objective (cost t ε β) y =
        ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ)) ∧
    (∃ (r : V I) (l : List (V I)),
      IsTour r l ∧
      pathCost (cost t ε β) r l r =
        ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) ∧
      ∀ a m, IsTour a m →
        pathCost (cost t ε β) r l r ≤ pathCost (cost t ε β) a m a) := by
  obtain ⟨σ,r,l,hLP,hLPValue,hTour,hTourValue⟩ := sharp ht hc hε hβ
  refine ⟨⟨x σ,hLP,hLPValue⟩,
    ⟨(r,0,false),PrismTour.expand r l,hTour,hTourValue,?_⟩⟩
  intro a m hm
  rw [hTourValue]
  exact tour_lower t hε hβ hm

private theorem excess_zero_of_lp_value (t : BinTree I) {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 ≤ β) {y : V I → V I → ℝ}
    (hy : SubtourFeasible y)
    (hvalue : objective (cost t ε β) y =
      ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ)) :
    excess t y = 0 := by
  have hTH : 9 * (Fintype.card I : ℝ) ≤
      (∑ i : I, ∑ j : Fin 3, cutWeight y (column i j)) +
      ∑ i : I, cutWeight y (blueHandle i) := by
    linarith only [PrismGap.degree_bound hy,teeth_lower hy]
  have hAB := abColumns_lower hy
  have hβAB := mul_le_mul_of_nonneg_left hAB hβ
  have hE := PrismGap.excess_nonneg t hy
  have hobj := objective_eq t ε β hy
  have hprod_nonneg : 0 ≤ ε * excess t y := mul_nonneg hε.le hE
  have hprod_le : ε * excess t y ≤ 0 := by
    nlinarith only [hTH,hβAB,hobj,hvalue]
  have hprod : ε * excess t y = 0 := le_antisymm hprod_le hprod_nonneg
  exact (mul_eq_zero.mp hprod).resolve_left hε.ne'

/-- Each optimal LP point is tight on the full subtree family. -/
theorem lp_optimal_all_cuts {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    {y : V I → V I → ℝ} (ho : IsLPOptimum (cost t ε β) y) :
    ∀ P ∈ family t, cutWeight y P = 2 := by
  obtain ⟨σ,_,_,hLP,hLPValue,_,_⟩ := sharp ht hc hε hβ
  have hupper : objective (cost t ε β) y ≤
      ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ) := by
    rw [← hLPValue]
    exact ho.2 _ hLP.1
  have hlower := lp_lower t hε hβ ho.1
  have hvalue : objective (cost t ε β) y =
      ε * baseline t + (9 + 2 * β) * (Fintype.card I : ℝ) :=
    le_antisymm hupper hlower
  have he := excess_zero_of_lp_value t hε hβ ho.1 hvalue
  intro P hP
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun Q hQ => sub_nonneg.mpr
      (ho.1.subtour Q (PrismGap.proper t Q hQ).1 (PrismGap.proper t Q hQ).2))).mp he P hP)

private theorem excess_zero_of_tour_value (t : BinTree I) {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 ≤ β) {y : V I → V I → ℝ}
    (hy : SubtourFeasible y)
    (hcomb : 10 * (Fintype.card I : ℝ) ≤
      (∑ i : I, cutWeight y (blueHandle i)) +
      ∑ i : I, ∑ j : Fin 3, cutWeight y (column i j))
    (hvalue : objective (cost t ε β) y =
      ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ)) :
    excess t y = 0 := by
  have hAB := abColumns_lower hy
  have hβAB := mul_le_mul_of_nonneg_left hAB hβ
  have hE := PrismGap.excess_nonneg t hy
  have hobj := objective_eq t ε β hy
  have hprod_nonneg : 0 ≤ ε * excess t y := mul_nonneg hε.le hE
  have hprod_le : ε * excess t y ≤ 0 := by
    nlinarith only [hcomb,hβAB,hobj,hvalue]
  have hprod : ε * excess t y = 0 := le_antisymm hprod_le hprod_nonneg
  exact (mul_eq_zero.mp hprod).resolve_left hε.ne'

/-- Each optimal tour is tight on the full subtree family. -/
theorem tour_optimal_all_cuts {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    {r : V I} {l : List (V I)} (h : IsTour r l)
    (ho : ∀ a m, IsTour a m →
      pathCost (cost t ε β) r l r ≤ pathCost (cost t ε β) a m a) :
    ∀ P ∈ family t, crossing (fun v => decide (v ∈ P)) r l r = 2 := by
  obtain ⟨_,r₀,l₀,_,_,hTour,hTourValue⟩ := sharp ht hc hε hβ
  have hupper : pathCost (cost t ε β) r l r ≤
      ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) := by
    rw [← hTourValue]
    exact ho _ _ hTour
  have hlower := tour_lower t hε hβ h
  have hvalue : pathCost (cost t ε β) r l r =
      ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) :=
    le_antisymm hupper hlower
  letI : Nonempty I := ⟨r.1⟩
  obtain ⟨y,hy,hcut,hpath⟩ := tour_point h
  have hcomb : 10 * (Fintype.card I : ℝ) ≤
      (∑ i : I, cutWeight y (blueHandle i)) +
      ∑ i : I, ∑ j : Fin 3, cutWeight y (column i j) := by
    rw [← sum_add_distrib]
    simp only [hcut,mem_blueHandle,mem_column]
    exact_mod_cast PrismTour.sum_comb_bound h
  have hobjective : objective (cost t ε β) y =
      ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) := by
    rw [hpath _ (symm t ε β),hvalue]
  have he := excess_zero_of_tour_value t hε hβ hy hcomb hobjective
  intro P hP
  have hw : cutWeight y P = 2 :=
    sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun Q hQ => sub_nonneg.mpr
        (hy.subtour Q (PrismGap.proper t Q hQ).1 (PrismGap.proper t Q hQ).2))).mp he P hP)
  rw [hcut] at hw
  exact_mod_cast hw

#print axioms symm
#print axioms triangle
#print axioms positive
#print axioms objective_eq
#print axioms lp_lower
#print axioms tour_lower
#print axioms sharp
#print axioms exact_optima
#print axioms lp_optimal_all_cuts
#print axioms tour_optimal_all_cuts

end PrismScale
