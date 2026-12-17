import PrismAttainment
import PrismLimits
import TourMoments
import TriangleComb

namespace PrismCombPrice
open Finset FractionalCuts LaminarHeights LiftedSubtour PrismGap PrismPoint
open TreeBalance TreeBalance.BinTree TSPRealTours
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [DecidableEq I] [Fintype I]

private theorem cutWeight_eq_row_sub {x : V I → V I → ℝ}
    (hx : SubtourFeasible x) (U : Finset (V I)) :
    cutWeight x U = ∑ u ∈ U, (2 - ∑ v ∈ U, x u v) := by
  unfold cutWeight crossWeight
  apply sum_congr rfl
  intro u hu
  have hr := hx.row_sum u
  rw [← sum_add_sum_compl U] at hr
  linarith

private theorem cutWeight_triple {x : V I → V I → ℝ} (hx : SubtourFeasible x)
    {a b c : V I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cutWeight x {a,b,c} = 6 - 2 * (x a b + x a c + x b c) := by
  rw [cutWeight_eq_row_sub hx]
  simp [hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,hx.symm,hx.diag_zero]
  ring

private theorem column_eq_pair (i : I) (j : Fin 3) :
    column i j = {(i,j,true),(i,j,false)} := by
  ext ⟨k,l,b⟩
  simp only [mem_column,mem_insert,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    cases b <;> simp
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> simp

private theorem blueHandle_eq_triple (i : I) :
    blueHandle i = {(i,0,true),(i,1,true),(i,2,true)} := by
  ext ⟨k,j,b⟩
  fin_cases j <;> cases b <;> simp

/-- At level one, the sum of the four cut weights is ten or more for each block. -/
theorem block_comb {m : Finset (V I × V I) → ℝ} (hm : Signed 1 m) (i : I) :
    10 ≤ cutWeight (fun u v => m {(u,v)}) (blueHandle i) +
      ∑ j : Fin 3, cutWeight (fun u v => m {(u,v)}) (column i j) := by
  let x : V I → V I → ℝ := fun u v => m {(u,v)}
  let a : V I := (i,0,true)
  let b : V I := (i,1,true)
  let c : V I := (i,2,true)
  let u : V I := (i,0,false)
  let v : V I := (i,1,false)
  let w : V I := (i,2,false)
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  have hu : u ∉ ({a,b,c} : Finset (V I)) := by simp [u,a,b,c]
  have hv : v ∉ ({a,b,c} : Finset (V I)) := by simp [v,a,b,c]
  have hw : w ∉ ({a,b,c} : Finset (V I)) := by simp [w,a,b,c]
  have hcomb := hm.triangle_comb hab hac hbc hu hv hw
  have hx : SubtourFeasible x := hm.projection
  have hhandle : cutWeight x (blueHandle i) =
      6 - 2 * (x a b + x a c + x b c) := by
    rw [blueHandle_eq_triple]
    exact cutWeight_triple hx hab hac hbc
  have hau : a ≠ u := by simp [a,u]
  have hbv : b ≠ v := by simp [b,v]
  have hcw : c ≠ w := by simp [c,w]
  have hcol0 : cutWeight x (column i 0) = 4 - 2 * x a u := by
    rw [column_eq_pair]
    exact TourMoments.cut_pair hx hau
  have hcol1 : cutWeight x (column i 1) = 4 - 2 * x b v := by
    rw [column_eq_pair]
    exact TourMoments.cut_pair hx hbv
  have hcol2 : cutWeight x (column i 2) = 4 - 2 * x c w := by
    rw [column_eq_pair]
    exact TourMoments.cut_pair hx hcw
  change 10 ≤ cutWeight x (blueHandle i) + ∑ j : Fin 3, cutWeight x (column i j)
  rw [hhandle]
  have hsum : (∑ j : Fin 3, cutWeight x (column i j)) =
      cutWeight x (column i 0) + cutWeight x (column i 1) +
        cutWeight x (column i 2) := by
    rw [Fin.sum_univ_three]
  rw [hsum,hcol0,hcol1,hcol2]
  change x a b + x a c + x b c + x a u + x b v + x c w ≤ 4 at hcomb
  linarith

private theorem scaled_lower_of_comb (t : BinTree I) {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 ≤ β) {m : Finset (V I × V I) → ℝ}
    (hm : Signed 1 m)
    (hcomb : ∀ i : I,
      10 ≤ cutWeight (fun u v => m {(u,v)}) (blueHandle i) +
        ∑ j : Fin 3, cutWeight (fun u v => m {(u,v)}) (column i j)) :
    ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) ≤
      objective (PrismScale.cost t ε β) (fun u v => m {(u,v)}) := by
  let x : V I → V I → ℝ := fun u v => m {(u,v)}
  have hx : SubtourFeasible x := hm.projection
  have hcomb_sum : 10 * (Fintype.card I : ℝ) ≤
      (∑ i : I, cutWeight x (blueHandle i)) +
        ∑ i : I, ∑ j : Fin 3, cutWeight x (column i j) := by
    calc
      _ = ∑ _i : I, (10 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : I, (cutWeight x (blueHandle i) +
          ∑ j : Fin 3, cutWeight x (column i j)) :=
        sum_le_sum fun i _ => hcomb i
      _ = _ := by rw [sum_add_distrib]
  have hab := PrismScale.abColumns_lower hx
  have hβab := mul_le_mul_of_nonneg_left hab hβ
  have he := PrismGap.excess_nonneg t hx
  have hεe := mul_nonneg hε.le he
  rw [PrismScale.objective_eq t ε β hx]
  nlinarith

/-- An optimal tour gives signed moments with the same cost. -/
theorem signed_attainment {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (d : ℕ) :
    ∃ m : Finset (V I × V I) → ℝ,
      Signed d m ∧
      objective (PrismScale.cost t ε β) (fun u v => m {(u,v)}) =
        ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) := by
  obtain ⟨i,hi⟩ := t.leaves_nonempty
  letI : Nonempty I := ⟨i⟩
  obtain ⟨_,⟨r,l,htour,hvalue,_⟩⟩ := PrismScale.exact_optima ht hc hε hβ
  have hcard : 3 ≤ Fintype.card (V I) := by
    simp only [V,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have hn : 0 < Fintype.card I := Fintype.card_pos
    omega
  obtain ⟨x,h01,hsigned,_,hobjective⟩ :=
    TourMoments.exists_signed_tour_point hcard htour
  refine ⟨TourMoments.moment x,hsigned d,?_⟩
  have hsingle (u v : V I) : TourMoments.moment x {(u,v)} = x u v := by
    simpa using TourMoments.moment_insert_one h01 (∅ : Finset (V I × V I)) u v
  simp_rw [hsingle]
  exact (hobjective (PrismScale.cost t ε β) (PrismScale.symm t ε β)).trans hvalue

/-- For the scaled table, level one gives the tour optimum. -/
theorem signed_one_exact {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) :
    (∀ m : Finset (V I × V I) → ℝ, Signed 1 m →
      ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) ≤
        objective (PrismScale.cost t ε β) (fun u v => m {(u,v)})) ∧
    ∃ m : Finset (V I × V I) → ℝ,
      Signed 1 m ∧
      objective (PrismScale.cost t ε β) (fun u v => m {(u,v)}) =
        ε * baseline t + (10 + 2 * β) * (Fintype.card I : ℝ) := by
  refine ⟨?_,signed_attainment ht hc hε hβ 1⟩
  intro m hm
  exact scaled_lower_of_comb t hε hβ hm (block_comb hm)

/-- Level one gives the tour optimum for the rational cost table. -/
theorem rational_signed_one_exact {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) {ε : ℚ} (hε : 0 < ε) :
    (∀ m : Finset (V I × V I) → ℝ, Signed 1 m →
      (ε : ℝ) * baseline t + 12 * (Fintype.card I : ℝ) ≤
        objective (fun u v => (PrismLimits.rationalCost t ε 1 u v : ℝ))
          (fun u v => m {(u,v)})) ∧
    ∃ m : Finset (V I × V I) → ℝ,
      Signed 1 m ∧
      objective (fun u v => (PrismLimits.rationalCost t ε 1 u v : ℝ))
        (fun u v => m {(u,v)}) =
          (ε : ℝ) * baseline t + 12 * (Fintype.card I : ℝ) := by
  have hεreal : (0 : ℝ) < ε := by exact_mod_cast hε
  have he := signed_one_exact ht hc hεreal (by norm_num : (0 : ℝ) ≤ 1)
  constructor
  · intro m hm
    have h := he.1 m hm
    simp only [PrismLimits.cast_rationalCost,Rat.cast_one] at h ⊢
    norm_num at h ⊢
    exact h
  · obtain ⟨m,hm,hvalue⟩ := he.2
    refine ⟨m,hm,?_⟩
    simp only [PrismLimits.cast_rationalCost,Rat.cast_one]
    norm_num at hvalue ⊢
    exact hvalue

private theorem teeth_le_excess {t : BinTree I} (hc : t.leaves = univ)
    {x : V I → V I → ℝ} (hx : SubtourFeasible x) :
    (∑ i : I, ∑ j : Fin 3, cutWeight x (column i j)) ≤
      6 * (Fintype.card I : ℝ) + excess t x := by
  let f : I × Fin 3 → Finset (V I) := fun p => column p.1 p.2
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have hv : (i,j,false) ∈ column k l := by
      change (i,j,false) ∈ f (k,l)
      rw [← he]
      simp [f]
    exact Prod.ext (mem_column.mp hv).1 (mem_column.mp hv).2
  have hs : univ.image f ⊆ family t := by
    intro P hP
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hP
    refine mem_erase.mpr ⟨?_,(mem_prismExpand_subtrees hc _).mpr (.inr (.inl ⟨i,j,rfl⟩))⟩
    exact (PrismPoint.isTightCut_column 1 i j).2.1
  have he : ∑ P ∈ univ.image f, (cutWeight x P - 2) ≤ excess t x :=
    sum_le_sum_of_subset_of_nonneg hs fun P hP _ =>
      sub_nonneg.mpr (hx.subtour P (PrismGap.proper t P hP).1
        (PrismGap.proper t P hP).2)
  rw [sum_image hf.injOn,Fintype.sum_prod_type] at he
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    Nat.cast_ofNat] at he
  linarith

/-- Level one gives the tour optimum for the cost in `PrismGap`. -/
theorem original_signed_one_exact {t : BinTree I} (ht : t.DisjointSubtrees)
    (hc : t.leaves = univ) :
    (∀ m : Finset (V I × V I) → ℝ, Signed 1 m →
      baseline t + 4 * (Fintype.card I : ℝ) ≤
        objective (PrismGap.cost t) (fun u v => m {(u,v)})) ∧
    ∃ m : Finset (V I × V I) → ℝ,
      Signed 1 m ∧
      objective (PrismGap.cost t) (fun u v => m {(u,v)}) =
        baseline t + 4 * (Fintype.card I : ℝ) := by
  constructor
  · intro m hm
    let x : V I → V I → ℝ := fun u v => m {(u,v)}
    have hx : SubtourFeasible x := hm.projection
    have hcomb_sum : 10 * (Fintype.card I : ℝ) ≤
        (∑ i : I, cutWeight x (blueHandle i)) +
          ∑ i : I, ∑ j : Fin 3, cutWeight x (column i j) := by
      calc
        _ = ∑ _i : I, (10 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ i : I, (cutWeight x (blueHandle i) +
            ∑ j : Fin 3, cutWeight x (column i j)) :=
          sum_le_sum fun i _ => block_comb hm i
        _ = _ := by rw [sum_add_distrib]
    have hteeth := teeth_le_excess hc hx
    have he := PrismGap.excess_nonneg t hx
    rw [PrismGap.objective_eq t hx]
    nlinarith
  · obtain ⟨σ,r,l,_,_,htour,hvalue⟩ := PrismGap.sharp ht hc
    obtain ⟨i,hi⟩ := t.leaves_nonempty
    letI : Nonempty I := ⟨i⟩
    have hcard : 3 ≤ Fintype.card (V I) := by
      simp only [V,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      have hn : 0 < Fintype.card I := Fintype.card_pos
      omega
    obtain ⟨x,h01,hsigned,_,hobjective⟩ :=
      TourMoments.exists_signed_tour_point hcard htour
    refine ⟨TourMoments.moment x,hsigned 1,?_⟩
    have hsingle (u v : V I) : TourMoments.moment x {(u,v)} = x u v := by
      simpa using TourMoments.moment_insert_one h01 (∅ : Finset (V I × V I)) u v
    simp_rw [hsingle]
    exact (hobjective (PrismGap.cost t) (PrismGap.symm t)).trans hvalue

#print axioms cutWeight_eq_row_sub
#print axioms cutWeight_triple
#print axioms block_comb
#print axioms signed_one_exact
#print axioms rational_signed_one_exact
#print axioms original_signed_one_exact
#print axioms signed_attainment
end
end PrismCombPrice
