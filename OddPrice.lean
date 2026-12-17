import PairCyclePrice
import PrismTightRank
import SignedPenalty

namespace OddPrice

open Finset FractionalCuts LiftedSubtour PrismForest
open SelectedCutTours TSPRealTours TourHull CutObjectives

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The priced family contains one two-vertex cut for each column. -/
def columns : Finset (Finset (V I)) :=
  univ.image CombGap.column

/-- Different columns give different two-vertex cuts. -/
theorem column_injective : Function.Injective (CombGap.column : I → Finset (V I)) := by
  intro i j h
  have hm : (i,false) ∈ CombGap.column j := by
    rw [← h]
    simp [CombGap.column]
  simpa [CombGap.column] using hm

@[simp] theorem columns_card : (columns (I := I)).card = Fintype.card I := by
  calc
    (columns (I := I)).card = univ.card :=
      card_image_iff.mpr (Set.injOn_of_injective (column_injective (I := I)))
    _ = Fintype.card I := card_univ

private theorem columns_nonempty {A : Finset (V I)}
    (hA : A ∈ columns (I := I)) : A.Nonempty := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  exact PairLifting.column_nonempty i

private theorem columns_proper (hn : 3 ≤ Fintype.card I) {A : Finset (V I)}
    (hA : A ∈ columns (I := I)) : A ≠ univ := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  exact PairLifting.column_proper hn i

theorem tight_iff (hn : 3 ≤ Fintype.card I) {x : V I → V I → ℝ} :
    Tight (columns (I := I)) x ↔
      ∀ i : I, cutWeight x (CombGap.column i) = 2 := by
  constructor
  · intro ht i
    exact ht _ (by simp [columns]) (PairLifting.column_nonempty i)
      (PairLifting.column_proper hn i)
  · intro ht A hA _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact ht i

private theorem family_spec (hn : 3 ≤ Fintype.card I) :
    ∀ A ∈ columns (I := I), A.Nonempty ∧ A ≠ univ := by
  intro A hA
  exact ⟨columns_nonempty hA,columns_proper hn hA⟩

/-- The priced value changes by one at level `k`. -/
def value (k d : ℕ) (P : ℝ) : ℝ :=
  4 * (Fintype.card I : ℝ) + (if d < k then 0 else 1) +
    2 * P * Fintype.card I

private theorem face_lower_at_k {k : ℕ} (hk : Fintype.card I = 2*k + 1)
    (hn : 3 ≤ Fintype.card I)
    {m : Finset (V I × V I) → ℝ} (hm : Signed k m)
    (ht : Tight (columns (I := I)) (fun u v => m {(u,v)})) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      objective CombGap.cost (fun u v => m {(u,v)}) := by
  have h := (PrismRank.tight_levels hk hn k).1 m
    ⟨hm,(tight_iff hn).mp ht⟩
  simpa using h

/-- One finite price enforces the column face at the threshold level. -/
theorem exists_price {k : ℕ} (hk : Fintype.card I = 2*k + 1)
    (hn : 3 ≤ Fintype.card I) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : ℝ, L ≤ P →
      ∀ m : Finset (V I × V I) → ℝ, Signed k m →
      let x := fun u v => m {(u,v)}
      value (I := I) k k P ≤
        objective (PairCyclePrice.cost (columns (I := I)) P) x ∧
      (objective (PairCyclePrice.cost (columns (I := I)) P) x =
          value (I := I) k k P →
        Tight (columns (I := I)) x) := by
  obtain ⟨L,hL,hprice⟩ := SignedPenalty.price k (columns (I := I))
    CombGap.cost (4 * (Fintype.card I : ℝ) + 1) (family_spec hn)
    (fun m hm ht => face_lower_at_k hk hn hm ht)
  refine ⟨L,hL,?_⟩
  intro P hP m hm x
  have h := hprice P hP m hm
  rw [PairCyclePrice.objective_cost _ _ hm.base.symm]
  simpa [value] using h

theorem penalty_lower (hn : 3 ≤ Fintype.card I)
    {d : ℕ} {m : Finset (V I × V I) → ℝ} (hm : Signed d m) :
    2 * (Fintype.card I : ℝ) ≤
      ∑ A ∈ columns (I := I), cutWeight (fun u v => m {(u,v)}) A := by
  calc
    2 * (Fintype.card I : ℝ) =
        ∑ _A ∈ columns (I := I), (2 : ℝ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun A hA =>
      hm.projection.subtour A (columns_nonempty hA) (columns_proper hn hA)

private theorem tight_of_penalty_eq (hn : 3 ≤ Fintype.card I)
    {d : ℕ} {m : Finset (V I × V I) → ℝ} (hm : Signed d m)
    (heq : (∑ A ∈ columns (I := I), cutWeight (fun u v => m {(u,v)}) A) =
      2 * (Fintype.card I : ℝ)) :
    Tight (columns (I := I)) (fun u v => m {(u,v)}) := by
  have hnonneg (A) (hA : A ∈ columns (I := I)) :
      0 ≤ cutWeight (fun u v => m {(u,v)}) A - 2 :=
    sub_nonneg.mpr
      (hm.projection.subtour A (columns_nonempty hA) (columns_proper hn hA))
  have hzero :
      (∑ A ∈ columns (I := I),
        (cutWeight (fun u v => m {(u,v)}) A - 2)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,heq,columns_card]
    ring
  intro A hA _ _
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnonneg).mp hzero A hA)

/-- The same priced metric has the exact threshold at each signed level. -/
theorem exact_levels {k : ℕ} (hk : Fintype.card I = 2*k + 1)
    (hn : 3 ≤ Fintype.card I) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : ℝ, L ≤ P → ∀ d : ℕ,
      (∀ m : Finset (V I × V I) → ℝ, Signed d m →
        value (I := I) k d P ≤
            objective (PairCyclePrice.cost (columns (I := I)) P)
              (fun u v => m {(u,v)}) ∧
          (objective (PairCyclePrice.cost (columns (I := I)) P)
                (fun u v => m {(u,v)}) = value (I := I) k d P →
            Tight (columns (I := I)) (fun u v => m {(u,v)}))) ∧
      ∃ m : Finset (V I × V I) → ℝ,
        Signed d m ∧
        objective (PairCyclePrice.cost (columns (I := I)) P)
            (fun u v => m {(u,v)}) = value (I := I) k d P ∧
        Tight (columns (I := I)) (fun u v => m {(u,v)}) := by
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨L,hL,hprice⟩ := exists_price hk hn
  refine ⟨L,hL,?_⟩
  intro P hP d
  constructor
  · intro m hm
    by_cases hd : d < k
    · have hb := CombGap.lp_lower hm.projection
      have hp := penalty_lower hn hm
      rw [PairCyclePrice.objective_cost _ _ hm.base.symm]
      constructor
      · simp only [value,hd,if_true]
        nlinarith
      · intro he
        have hPpos : 0 < P := lt_of_lt_of_le hL hP
        simp only [value,hd,if_true] at he
        apply tight_of_penalty_eq hn hm
        nlinarith
    · have hkd : k ≤ d := by omega
      have h := hprice P hP m (hm.mono hkd)
      simpa [value,hd] using h
  · obtain ⟨m,⟨hm,hcolumns⟩,hbase⟩ := (PrismRank.tight_levels hk hn d).2
    have htight : Tight (columns (I := I)) (fun u v => m {(u,v)}) :=
      (tight_iff hn).mpr hcolumns
    refine ⟨m,hm,?_,htight⟩
    rw [PairCyclePrice.objective_cost _ _ hm.base.symm,hbase]
    have hsum :
        (∑ A ∈ columns (I := I), cutWeight (fun u v => m {(u,v)}) A) =
          2 * (Fintype.card I : ℝ) := by
      calc
        _ = ∑ _A ∈ columns (I := I), (2 : ℝ) :=
          sum_congr rfl fun A hA => htight A hA (columns_nonempty hA)
            (columns_proper hn hA)
        _ = _ := by simp [mul_comm]
    rw [hsum]
    simp only [value]
    ring

/-- A tour attains the upper value and crosses each column two times. -/
theorem tour_attainment {k : ℕ} (hk : Fintype.card I = 2*k + 1)
    (hn : 3 ≤ Fintype.card I) (P : ℝ) :
    ∃ r : V I, ∃ l : List (V I), IsTour r l ∧
      pathCost (PairCyclePrice.cost (columns (I := I)) P) r l r =
        value (I := I) k k P ∧
      ∀ A ∈ columns (I := I),
        crossing (fun v => decide (v ∈ A)) r l r = 2 := by
  obtain ⟨r,l,htour,hbase⟩ :=
    PrismAttainment.exists_tour_at_bound (I := I) ⟨k,hk⟩ hn
  have hvertices : 3 ≤ Fintype.card (V I) := by
    simp only [V,Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨x,h01,hm,hcut,hobjective⟩ :=
    TourMoments.exists_signed_tour_point hvertices htour
  have hsingle (u v : V I) : TourMoments.moment x {(u,v)} = x u v := by
    simpa using TourMoments.moment_insert_one h01
      (∅ : Finset (V I × V I)) u v
  have hproj : (fun u v => TourMoments.moment x {(u,v)}) = x := by
    funext u v
    exact hsingle u v
  have hsymm : ∀ u v, x u v = x v u := by
    intro u v
    rw [← hsingle u v,← hsingle v u]
    exact (hm 0).base.symm u v
  have hbaseMoment :
      objective CombGap.cost (fun u v => TourMoments.moment x {(u,v)}) =
        4 * (Fintype.card I : ℝ) + 1 := by
    rw [hproj,hobjective CombGap.cost CombGap.symm,hbase]
  have hcolumns :=
    (PrismRank.high_level_columns hk (le_refl (2*k)) (hm (2*k)) hbaseMoment).1
  have htight : Tight (columns (I := I)) x := by
    apply (tight_iff hn).mpr
    intro i
    simpa [hproj] using hcolumns i
  have hsum : (∑ A ∈ columns (I := I), cutWeight x A) =
      2 * (Fintype.card I : ℝ) := by
    calc
      _ = ∑ _A ∈ columns (I := I), (2 : ℝ) :=
        sum_congr rfl fun A hA => htight A hA (columns_nonempty hA)
          (columns_proper hn hA)
      _ = _ := by simp [mul_comm]
  have hpriced :
      objective (PairCyclePrice.cost (columns (I := I)) P) x =
        value (I := I) k k P := by
    rw [PairCyclePrice.objective_cost _ _
      hsymm,
      hobjective CombGap.cost CombGap.symm,hbase,hsum]
    simp [value]
    ring
  refine ⟨r,l,htour,(hobjective _ (PairCyclePrice.cost_symm _ _)).symm.trans hpriced,?_⟩
  intro A hA
  have hc := htight A hA (columns_nonempty hA) (columns_proper hn hA)
  rw [hcut] at hc
  exact_mod_cast hc

/-- At each nonnegative price, the high signed levels give the tour value.
Each optimum lies on the column face, even at zero price. -/
theorem high_level_exactness {k d : ℕ} (hk : Fintype.card I = 2*k + 1)
    (hn : 3 ≤ Fintype.card I) (hd : 2*k ≤ d) {P : ℝ} (hP : 0 ≤ P)
    {m : Finset (V I × V I) → ℝ} (hm : Signed d m) :
    let x := fun u v => m {(u,v)}
    value (I := I) k k P ≤ objective (PairCyclePrice.cost (columns (I := I)) P) x ∧
      (objective (PairCyclePrice.cost (columns (I := I)) P) x = value (I := I) k k P →
        Tight (columns (I := I)) x) := by
  intro x
  have hbase : 4 * (Fintype.card I : ℝ) + 1 ≤ objective CombGap.cost x :=
    (PrismRank.levels ⟨k,hk⟩ hn d).2.2.2.1 (by omega) m hm
  have hcuts : P * (2 * (Fintype.card I : ℝ)) ≤
      P * ∑ A ∈ columns (I := I), cutWeight x A :=
    mul_le_mul_of_nonneg_left (penalty_lower hn hm) hP
  rw [PairCyclePrice.objective_cost _ _ hm.base.symm]
  simp only [value,lt_self_iff_false,if_false]
  constructor
  · linarith only [hbase,hcuts]
  · intro he
    have hcost : objective CombGap.cost x = 4 * (Fintype.card I : ℝ) + 1 :=
      by linarith only [hbase,hcuts,he]
    exact (tight_iff hn).mpr (PrismRank.high_level_columns hk hd hm hcost).1

/-- Each optimal tour has two crossings per column at each nonnegative price. -/
theorem tour_exactness {k : ℕ} (hk : Fintype.card I = 2*k + 1)
    (hn : 3 ≤ Fintype.card I) {P : ℝ} (hP : 0 ≤ P) :
      (∀ r : V I, ∀ l : List (V I), IsTour r l →
        value (I := I) k k P ≤
            pathCost (PairCyclePrice.cost (columns (I := I)) P) r l r ∧
          (pathCost (PairCyclePrice.cost (columns (I := I)) P) r l r =
              value (I := I) k k P →
            ∀ A ∈ columns (I := I),
              crossing (fun v => decide (v ∈ A)) r l r = 2)) ∧
      ∃ r : V I, ∃ l : List (V I), IsTour r l ∧
        pathCost (PairCyclePrice.cost (columns (I := I)) P) r l r =
          value (I := I) k k P := by
  constructor
  · intro r l htour
    have hvertices : 3 ≤ Fintype.card (V I) := by
      simp only [V,Fintype.card_prod,Fintype.card_bool]
      omega
    obtain ⟨x,h01,hm,hcut,hobjective⟩ :=
      TourMoments.exists_signed_tour_point hvertices htour
    have hsingle (u v : V I) : TourMoments.moment x {(u,v)} = x u v := by
      simpa using TourMoments.moment_insert_one h01
        (∅ : Finset (V I × V I)) u v
    have hproj : (fun u v => TourMoments.moment x {(u,v)}) = x := by
      funext u v
      exact hsingle u v
    have hb := high_level_exactness hk hn le_rfl hP (hm (2*k))
    dsimp only at hb
    rw [hproj,hobjective _ (PairCyclePrice.cost_symm _ _)] at hb
    refine ⟨hb.1,fun he A hA => ?_⟩
    have htight := hb.2 he
    have hc := htight A hA (columns_nonempty hA) (columns_proper hn hA)
    rw [hcut] at hc
    exact_mod_cast hc
  · obtain ⟨r,l,htour,hvalue,_⟩ := tour_attainment hk hn P
    exact ⟨r,l,htour,hvalue⟩

#print axioms columns_card
#print axioms exists_price
#print axioms exact_levels
#print axioms tour_attainment
#print axioms high_level_exactness
#print axioms tour_exactness

end

end OddPrice
