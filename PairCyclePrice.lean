import PairLower
import PrismAttainment
import SignedPenalty

namespace PairCyclePrice

open Finset FractionalCuts LiftedSubtour PairCycle PairMarginals
open SelectedCutTours TSPRealTours TourHull CutObjectives

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The sum of the cut semimetrics in one finite family. -/
def cutPenalty (F : Finset (Finset (I × Bool))) (u v : I × Bool) : ℝ :=
  ∑ A ∈ F, delta A u v

/-- Add the same price to each cut of an odd pair cycle. -/
def cost (F : Finset (Finset (I × Bool))) (P : ℝ) (u v : I × Bool) : ℝ :=
  CombGap.cost u v + P * cutPenalty F u v

omit [Fintype I] in
theorem cost_symm (F : Finset (Finset (I × Bool))) (P : ℝ) (u v : I × Bool) :
    cost F P u v = cost F P v u := by
  unfold cost cutPenalty
  rw [CombGap.symm]
  congr 1
  apply congrArg (fun z : ℝ => P * z)
  exact sum_congr rfl fun A _ => delta_symm A u v

omit [Fintype I] in
theorem cost_triangle (F : Finset (Finset (I × Bool))) {P : ℝ} (hP : 0 ≤ P)
    (u v w : I × Bool) : cost F P u w ≤ cost F P u v + cost F P v w := by
  have hp : cutPenalty F u w ≤ cutPenalty F u v + cutPenalty F v w := by
    unfold cutPenalty
    rw [← sum_add_distrib]
    exact sum_le_sum fun A _ => delta_triangle A u v w
  unfold cost
  linarith [CombGap.triangle u v w,mul_le_mul_of_nonneg_left hp hP]

omit [Fintype I] in
theorem cost_self (F : Finset (Finset (I × Bool))) (P : ℝ) (u : I × Bool) :
    cost F P u u = 0 := by
  simp [cost,cutPenalty,CombGap.cost,delta]

omit [Fintype I] in
theorem cost_pos (F : Finset (Finset (I × Bool))) {P : ℝ} (hP : 0 ≤ P)
    {u v : I × Bool} (huv : u ≠ v) : 0 < cost F P u v := by
  have hp : 0 ≤ cutPenalty F u v := sum_nonneg fun A _ => delta_nonneg A u v
  unfold cost
  have hb : 0 < CombGap.cost u v := by
    rcases u with ⟨i,b⟩
    rcases v with ⟨j,c⟩
    by_cases hij : i = j
    · have hbc : b ≠ c := fun h => huv (Prod.ext hij h)
      simp [CombGap.cost,hij,hbc]
    · simp only [CombGap.cost,hij,if_false]
      split <;> norm_num
  exact add_pos_of_pos_of_nonneg hb (mul_nonneg hP hp)

theorem objective_cost (F : Finset (Finset (I × Bool))) (P : ℝ)
    {x : I × Bool → I × Bool → ℝ} (hx : ∀ u v, x u v = x v u) :
    objective (cost F P) x = objective CombGap.cost x +
      P * ∑ A ∈ F, cutWeight x A := by
  unfold cost cutPenalty
  rw [CutObjectives.objective_add,CutObjectives.objective_mul,
    CutObjectives.objective_sum]
  congr 1
  congr 1
  exact sum_congr rfl fun A _ => objective_delta hx A

private theorem cuts_nonempty {r : I} {l : List I}
    {A : Finset (I × Bool)} (hA : A ∈ PairFace.cuts r l) : A.Nonempty := by
  rw [PairFace.cuts,mem_union] at hA
  rcases hA with hA | hA
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact PairLifting.column_nonempty i
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hA
    exact (PairLifting.column_nonempty e.1).mono subset_union_left

private theorem cuts_proper {r : I} {l : List I}
    (hcard : 3 ≤ Fintype.card I) {A : Finset (I × Bool)}
    (hA : A ∈ PairFace.cuts r l) : A ≠ univ := by
  rw [PairFace.cuts,mem_union] at hA
  rcases hA with hA | hA
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact PairLifting.column_proper hcard i
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hA
    exact PairLifting.columns_union_proper hcard e.1 e.2

theorem penalty_lower {r : I} {l : List I} (hcard : 3 ≤ Fintype.card I)
    {x : I × Bool → I × Bool → ℝ} (hx : SubtourFeasible x) :
    2 * (PairFace.cuts r l).card ≤
      ∑ A ∈ PairFace.cuts r l, cutWeight x A := by
  calc
    2 * (PairFace.cuts r l).card = ∑ _A ∈ PairFace.cuts r l, (2 : ℝ) := by
      simp [Nat.cast_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun A hA => hx.subtour A (cuts_nonempty hA) (cuts_proper hcard hA)

theorem point_priced_value {r : I} {l : List I}
    (hcycle : IsSeparatedCycle r l) (hcard : 3 ≤ Fintype.card I) (P : ℝ) :
    objective (cost (PairFace.cuts r l) P) (PairLower.point r l) =
      4 * (Fintype.card I : ℝ) + 2 * P * (PairFace.cuts r l).card := by
  rw [objective_cost _ _ (PairLower.feasible hcycle hcard).symm,
    PairLower.point_value hcycle]
  have hcuts : (∑ A ∈ PairFace.cuts r l, cutWeight (PairLower.point r l) A) =
      2 * (PairFace.cuts r l).card := by
    calc
      _ = ∑ _A ∈ PairFace.cuts r l, (2 : ℝ) :=
        sum_congr rfl fun A hA => PairLower.all_cuts_tight hcycle hcard A hA
          (cuts_nonempty hA) (cuts_proper hcard hA)
      _ = _ := by simp [mul_comm]
  rw [hcuts]
  ring

theorem lp_optimal {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) {P : ℝ} (hP : 0 ≤ P) :
    IsLPOptimum (cost (PairFace.cuts r l) P) (PairLower.point r l) := by
  refine ⟨PairLower.feasible hcycle hcard,fun x hx => ?_⟩
  rw [point_priced_value hcycle hcard P,objective_cost _ _ hx.symm]
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hb := CombGap.lp_lower hx
  have hp := penalty_lower (r := r) (l := l) hcard hx
  nlinarith

/-- The fractional point attains the Held–Karp value with no added cut equations. -/
theorem heldKarp_value {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hcard : 3 ≤ Fintype.card I) {P : ℝ} (hP : 0 ≤ P) :
    IsLPOptimum (cost (PairFace.cuts r l) P) (PairLower.point r l) ∧
    objective (cost (PairFace.cuts r l) P) (PairLower.point r l) =
      4 * (Fintype.card I : ℝ) + 2 * P * (PairFace.cuts r l).card :=
  ⟨lp_optimal hcycle hcard hP,point_priced_value hcycle hcard P⟩

private def alternateRows : Bool → List I → List Bool
  | _, [] => []
  | b, _ :: rest => b :: alternateRows (!b) rest

omit [Fintype I] [DecidableEq I] in
@[simp] private theorem alternateRows_length (b : Bool) (cols : List I) :
    (alternateRows b cols).length = cols.length := by
  induction cols generalizing b with
  | nil => rfl
  | cons _ rest ih => simp [alternateRows,ih]

omit [Fintype I] [DecidableEq I] in
private theorem zip_alternateRows (b : Bool) (cols : List I) :
    cols.zip (alternateRows b cols) = PrismAttainment.alternatePairs b cols := by
  induction cols generalizing b with
  | nil => rfl
  | cons _ rest ih => simp [alternateRows,PrismAttainment.alternatePairs,ih]

omit [Fintype I] in
private theorem tailCost_alternate (u : I) (b : Bool) (cols : List I)
    (hcols : (u :: cols).Nodup) :
    tailCostPairs CombGap.cost u b (PrismAttainment.alternatePairs (!b) cols) =
      4 * (cols.length : ℝ) := by
  induction cols generalizing u b with
  | nil => simp [PrismAttainment.alternatePairs,tailCostPairs]
  | cons v rest ih =>
      have huv : u ≠ v := by
        intro huv
        exact (List.nodup_cons.mp hcols).1 (by simp [huv])
      have htail : (v :: rest).Nodup := (List.nodup_cons.mp hcols).2
      simp only [PrismAttainment.alternatePairs,tailCostPairs,List.length_cons,Nat.cast_add,
        Nat.cast_one]
      rw [ih v (!b) htail]
      cases b <;> simp [CombGap.cost,huv] <;> ring

omit [Fintype I] [DecidableEq I] in
private theorem lastPair_even (u : I) (b : Bool) (cols : List I)
    (heven : Even cols.length) :
    (lastPair u b (PrismAttainment.alternatePairs (!b) cols)).2 = b := by
  cases cols with
  | nil => rfl
  | cons v rest =>
      cases rest with
      | nil => simp at heven
      | cons w tail =>
          have htail : Even tail.length := by
            rcases heven with ⟨k,hk⟩
            refine ⟨k - 1,?_⟩
            simp only [List.length_cons] at hk ⊢
            omega
          simp only [PrismAttainment.alternatePairs,lastPair,Bool.not_not]
          exact lastPair_even w b tail htail
termination_by cols.length

omit [Fintype I] [DecidableEq I] in
private theorem lastPair_fst_mem (u : I) (b : Bool) (cols : List I)
    (hne : cols ≠ []) :
    (lastPair u b (PrismAttainment.alternatePairs (!b) cols)).1 ∈ cols := by
  cases cols with
  | nil => exact (hne rfl).elim
  | cons v rest =>
      cases rest with
      | nil => simp [PrismAttainment.alternatePairs,lastPair]
      | cons w tail =>
          simp only [PrismAttainment.alternatePairs,lastPair]
          exact List.mem_cons_of_mem v (lastPair_fst_mem v (!b) (w :: tail) (by simp))
termination_by cols.length

omit [Fintype I] in
private theorem alternate_cycle_cost (r : I) (cols : List I)
    (hcols : (r :: cols).Nodup) (hne : cols ≠ []) (heven : Even cols.length) :
    cycleCostPairs CombGap.cost r false (PrismAttainment.alternatePairs true cols) =
      4 * ((cols.length + 1 : ℕ) : ℝ) + 1 := by
  have hlastRow := lastPair_even r false cols heven
  have hlastMem := lastPair_fst_mem r false cols hne
  have hlastCol : (lastPair r false (PrismAttainment.alternatePairs true cols)).1 ≠ r :=
    fun h => (List.nodup_cons.mp hcols).1 (h ▸ hlastMem)
  change CombGap.cost (r,false) (r,true) +
      tailCostPairs CombGap.cost r false (PrismAttainment.alternatePairs true cols) +
      CombGap.cost
        ((lastPair r false (PrismAttainment.alternatePairs true cols)).1,
          !(lastPair r false (PrismAttainment.alternatePairs true cols)).2) (r,false) = _
  have htail := tailCost_alternate r false cols hcols
  simp only [Bool.not_false] at htail hlastRow hlastMem
  rw [htail]
  simp only [CombGap.cost]
  rw [hlastRow]
  simp [hlastCol]
  ring

theorem dpMinCost_eq {r : I} {l : List I} (hcycle : IsSeparatedCycle r l)
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I) :
    dpMinCost CombGap.cost r l = 4 * (Fintype.card I : ℝ) + 1 := by
  have hlen : (r :: l).length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hcycle.columnOrder.2.1]
    congr 1
    ext i
    simp only [List.mem_toFinset,mem_univ,iff_true]
    exact hcycle.columnOrder.2.2 i
  have hne : l ≠ [] := by intro he; subst l; simp at hlen; omega
  have heven : Even l.length := by
    rcases hodd with ⟨k,hk⟩
    refine ⟨k,?_⟩
    simp only [List.length_cons] at hlen
    omega
  have hu := dpMinCost_le_cycleCostPairs CombGap.cost r l false
    (alternateRows true l) (alternateRows_length true l)
  rw [zip_alternateRows] at hu
  rw [alternate_cycle_cost r l hcycle.columnOrder.2.1 hne heven] at hu
  have htour := dpSolve_witness_isTour CombGap.cost r l hcycle.columnOrder
  have hl := PairLower.every_tour_cost hodd hcard htour
  rw [dpSolve_witness_pathCost CombGap.cost r l] at hl
  have hn : l.length + 1 = Fintype.card I := by
    simpa only [List.length_cons,Nat.add_comm] using hlen
  have hlen' : ((l.length + 1 : ℕ) : ℝ) = Fintype.card I := by
    exact_mod_cast hn
  rw [hlen'] at hu
  exact le_antisymm hu hl

/-- On the tight face, the tour value bounds the level-one cost from below. -/
theorem signed_one_face_lower {r j : I} {tail : List I}
    (hcycle : IsSeparatedCycle r (j :: tail))
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I)
    {m : Finset ((I × Bool) × (I × Bool)) → ℝ} (hm : Signed 1 m)
    (hface : Tight (PairFace.cuts r (j :: tail)) (fun u v => m {(u,v)})) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      objective CombGap.cost (fun u v => m {(u,v)}) := by
  have hcolumn : ∀ i,
      cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2 := by
    intro i
    exact hface _ (PairFace.column_mem_cuts r (j :: tail) i)
      (PairLifting.column_nonempty i) (PairLifting.column_proper hcard i)
  have hpair : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight (fun u v => m {(u,v)})
        (CombGap.column i ∪ CombGap.column k) = 2 := by
    intro i k hik
    exact hface _ (PairFace.union_mem_cuts hik)
      ((PairLifting.column_nonempty i).mono subset_union_left)
      (PairLifting.columns_union_proper hcard i k)
  rw [← dpMinCost_eq hcycle hodd hcard]
  exact PairLifting.signed_one_cycle_bound hm hcard CombGap.cost CombGap.symm
    r j tail hcycle hcolumn hpair

private theorem tight_of_cycle {r j : I} {tail : List I}
    {x : I × Bool → I × Bool → ℝ}
    (hcolumn : ∀ i, cutWeight x (CombGap.column i) = 2)
    (hpair : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2) :
    Tight (PairFace.cuts r (j :: tail)) x := by
  intro A hA _ _
  rw [PairFace.cuts,mem_union] at hA
  rcases hA with hA | hA
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact hcolumn i
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hA
    exact hpair e.1 e.2 (by simpa using he)

/-- A level-one witness attains the priced value on the tight face. -/
theorem signed_one_attainment {r j : I} {tail : List I}
    (hcycle : IsSeparatedCycle r (j :: tail))
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I) (P : ℝ) :
    ∃ m : Finset ((I × Bool) × (I × Bool)) → ℝ,
      Signed 1 m ∧
      objective (cost (PairFace.cuts r (j :: tail)) P) (fun u v => m {(u,v)}) =
        4 * (Fintype.card I : ℝ) + 1 +
          2 * P * (PairFace.cuts r (j :: tail)).card ∧
      Tight (PairFace.cuts r (j :: tail)) (fun u v => m {(u,v)}) := by
  obtain ⟨m,hm,hvalue,hcolumn,hpair⟩ :=
    PairTight.signed_one_tight_attainment hcard CombGap.cost CombGap.symm
      r j tail hcycle
  have htight := tight_of_cycle hcolumn hpair
  refine ⟨m,hm,?_,htight⟩
  rw [objective_cost _ _ hm.base.symm,hvalue,dpMinCost_eq hcycle hodd hcard]
  have hsum :
      (∑ A ∈ PairFace.cuts r (j :: tail),
        cutWeight (fun u v => m {(u,v)}) A) =
          2 * (PairFace.cuts r (j :: tail)).card := by
    calc
      _ = ∑ _A ∈ PairFace.cuts r (j :: tail), (2 : ℝ) :=
        sum_congr rfl fun A hA => htight A hA (cuts_nonempty hA)
          (cuts_proper hcard hA)
      _ = _ := by simp [mul_comm]
  rw [hsum]
  ring

/-- A tour attains the specified cost and gives weight two to each cut. -/
theorem tour_attainment {r j : I} {tail : List I}
    (hcycle : IsSeparatedCycle r (j :: tail))
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I) (P : ℝ) :
    ∃ a l, IsTour a l ∧
      pathCost (cost (PairFace.cuts r (j :: tail)) P) a l a =
        4 * (Fintype.card I : ℝ) + 1 +
          2 * P * (PairFace.cuts r (j :: tail)).card ∧
      ∀ A ∈ PairFace.cuts r (j :: tail),
        crossing (fun v => decide (v ∈ A)) a l a = 2 := by
  obtain ⟨σ,hvalue⟩ := exists_orient_eq_dpMinCost CombGap.cost r (j :: tail)
    hcycle.columnOrder.2.1
  let a := orientedAnchor r σ
  let l := orientedTail r (j :: tail) σ
  have htour : IsTour a l := isTour_oriented r (j :: tail) σ hcycle.columnOrder
  haveI : Nontrivial (I × Bool) := Fintype.one_lt_card_iff_nontrivial.mp (by
    simp only [Fintype.card_prod,Fintype.card_bool]
    omega)
  obtain ⟨x,hx,hcut,hobjective⟩ := tour_point htour
  have hcolumn : ∀ i, cutWeight x (CombGap.column i) = 2 := by
    intro i
    rw [hcut]
    have heq : (fun v : I × Bool => decide (v ∈ CombGap.column i)) = pairCut i := by
      funext v
      simp [pairCut,CombGap.column]
    rw [heq,PairTight.oriented_column_crossing hcycle.columnOrder hcard σ i]
    norm_num
  have hpair : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight x (CombGap.column i ∪ CombGap.column k) = 2 := by
    intro i k hik
    rw [hcut]
    have heq : (fun v : I × Bool =>
        decide (v ∈ CombGap.column i ∪ CombGap.column k)) = unionCut i k := by
      funext v
      simp [unionCut,CombGap.column]
    rw [heq,PairTight.oriented_adjacent_crossing hcycle hcard hik σ]
    norm_num
  have htight := tight_of_cycle hcolumn hpair
  have hbase : objective CombGap.cost x = 4 * (Fintype.card I : ℝ) + 1 := by
    rw [hobjective CombGap.cost CombGap.symm]
    change orientedTourCost CombGap.cost r (j :: tail) σ = _
    rw [hvalue,dpMinCost_eq hcycle hodd hcard]
  have hsum : (∑ A ∈ PairFace.cuts r (j :: tail), cutWeight x A) =
      2 * (PairFace.cuts r (j :: tail)).card := by
    calc
      _ = ∑ _A ∈ PairFace.cuts r (j :: tail), (2 : ℝ) :=
        sum_congr rfl fun A hA => htight A hA (cuts_nonempty hA)
          (cuts_proper hcard hA)
      _ = _ := by simp [mul_comm]
  have hpriced : objective (cost (PairFace.cuts r (j :: tail)) P) x =
      4 * (Fintype.card I : ℝ) + 1 +
        2 * P * (PairFace.cuts r (j :: tail)).card := by
    rw [objective_cost _ _ hx.symm,hbase,hsum]
    ring
  refine ⟨a,l,htour,(hobjective _ (cost_symm _ _)).symm.trans hpriced,?_⟩
  intro A hA
  have h := htight A hA (cuts_nonempty hA) (cuts_proper hcard hA)
  rw [hcut] at h
  exact_mod_cast h

/-- One finite cut price gives the face bound for all level-one witnesses. -/
theorem exists_signed_one_price {r j : I} {tail : List I}
    (hcycle : IsSeparatedCycle r (j :: tail))
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : ℝ, L ≤ P →
      ∀ m : Finset ((I × Bool) × (I × Bool)) → ℝ, Signed 1 m →
      let x := fun u v => m {(u,v)}
      4 * (Fintype.card I : ℝ) + 1 +
          2 * P * (PairFace.cuts r (j :: tail)).card ≤
        objective (cost (PairFace.cuts r (j :: tail)) P) x ∧
      (objective (cost (PairFace.cuts r (j :: tail)) P) x =
          4 * (Fintype.card I : ℝ) + 1 +
            2 * P * (PairFace.cuts r (j :: tail)).card →
        Tight (PairFace.cuts r (j :: tail)) x) := by
  let F := PairFace.cuts r (j :: tail)
  have hp : ∀ A ∈ F, A.Nonempty ∧ A ≠ univ := by
    intro A hA
    exact ⟨cuts_nonempty hA,cuts_proper hcard hA⟩
  obtain ⟨L,hL,hprice⟩ := SignedPenalty.price 1 F CombGap.cost
    (4 * (Fintype.card I : ℝ) + 1) hp (fun m hm ht =>
      signed_one_face_lower hcycle hodd hcard hm ht)
  refine ⟨L,hL,?_⟩
  intro P hP m hm x
  have h := hprice P hP m hm
  rw [objective_cost F P hm.base.symm]
  exact h

/-- A finite price gives exact level-one and tour values on the same metric. -/
theorem priced_exactness {r j : I} {tail : List I}
    (hcycle : IsSeparatedCycle r (j :: tail))
    (hodd : Odd (Fintype.card I)) (hcard : 3 ≤ Fintype.card I) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : ℝ, L ≤ P →
      (∀ m : Finset ((I × Bool) × (I × Bool)) → ℝ, Signed 1 m →
        let x := fun u v => m {(u,v)}
        4 * (Fintype.card I : ℝ) + 1 +
            2 * P * (PairFace.cuts r (j :: tail)).card ≤
          objective (cost (PairFace.cuts r (j :: tail)) P) x ∧
        (objective (cost (PairFace.cuts r (j :: tail)) P) x =
            4 * (Fintype.card I : ℝ) + 1 +
              2 * P * (PairFace.cuts r (j :: tail)).card →
          Tight (PairFace.cuts r (j :: tail)) x)) ∧
      (∀ a l, IsTour a l →
        4 * (Fintype.card I : ℝ) + 1 +
            2 * P * (PairFace.cuts r (j :: tail)).card ≤
          pathCost (cost (PairFace.cuts r (j :: tail)) P) a l a ∧
        (pathCost (cost (PairFace.cuts r (j :: tail)) P) a l a =
            4 * (Fintype.card I : ℝ) + 1 +
              2 * P * (PairFace.cuts r (j :: tail)).card →
          ∀ A ∈ PairFace.cuts r (j :: tail),
            crossing (fun v => decide (v ∈ A)) a l a = 2)) ∧
      (∃ m : Finset ((I × Bool) × (I × Bool)) → ℝ,
        Signed 1 m ∧
        objective (cost (PairFace.cuts r (j :: tail)) P) (fun u v => m {(u,v)}) =
          4 * (Fintype.card I : ℝ) + 1 +
            2 * P * (PairFace.cuts r (j :: tail)).card) ∧
      ∃ a l, IsTour a l ∧
        pathCost (cost (PairFace.cuts r (j :: tail)) P) a l a =
          4 * (Fintype.card I : ℝ) + 1 +
            2 * P * (PairFace.cuts r (j :: tail)).card := by
  obtain ⟨L,hL,hprice⟩ := exists_signed_one_price hcycle hodd hcard
  refine ⟨L,hL,?_⟩
  intro P hP
  have hsigned := hprice P hP
  refine ⟨hsigned,?_,?_,?_⟩
  · intro a l htour
    have hvertices : 3 ≤ Fintype.card (I × Bool) := by
      simp only [Fintype.card_prod,Fintype.card_bool]
      omega
    obtain ⟨x,h01,hm,hcut,hobjective⟩ :=
      TourMoments.exists_signed_tour_point hvertices htour
    have hsingle (u v : I × Bool) : TourMoments.moment x {(u,v)} = x u v := by
      simpa using TourMoments.moment_insert_one h01
        (∅ : Finset ((I × Bool) × (I × Bool))) u v
    have hproj : (fun u v => TourMoments.moment x {(u,v)}) = x := by
      funext u v
      exact hsingle u v
    have hb := hsigned (TourMoments.moment x) (hm 1)
    dsimp only at hb
    rw [hproj,hobjective _ (cost_symm _ _)] at hb
    refine ⟨hb.1,fun he A hA => ?_⟩
    have htight := hb.2 he
    have hc := htight A hA (cuts_nonempty hA) (cuts_proper hcard hA)
    rw [hcut] at hc
    exact_mod_cast hc
  · obtain ⟨m,hm,hvalue,_⟩ := signed_one_attainment hcycle hodd hcard P
    exact ⟨m,hm,hvalue⟩
  · obtain ⟨a,l,htour,hvalue,_⟩ := tour_attainment hcycle hodd hcard P
    exact ⟨a,l,htour,hvalue⟩

/-- The priced level-one and tour optima equal the Held–Karp value plus one. -/
theorem priced_unit_gap {r j : I} {tail : List I}
    (hcycle : IsSeparatedCycle r (j :: tail))
    (hcard : 3 ≤ Fintype.card I) (P : ℝ) :
    4 * (Fintype.card I : ℝ) + 1 +
        2 * P * (PairFace.cuts r (j :: tail)).card =
      objective (cost (PairFace.cuts r (j :: tail)) P)
        (PairLower.point r (j :: tail)) + 1 := by
  rw [point_priced_value hcycle hcard P]
  ring

#print axioms cost_triangle
#print axioms objective_cost
#print axioms lp_optimal
#print axioms heldKarp_value
#print axioms dpMinCost_eq
#print axioms signed_one_face_lower
#print axioms exists_signed_one_price
#print axioms signed_one_attainment
#print axioms tour_attainment
#print axioms priced_exactness
#print axioms priced_unit_gap

end

end PairCyclePrice
