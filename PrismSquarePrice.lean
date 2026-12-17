import OddPrice
import PrismMatching
import SquareFaces

namespace PrismSquarePrice

open Finset FractionalCuts LiftedSubtour PrismForest PrismPrice
open CutObjectives TourHull SubtourSquares

noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem column_penalty_eq {x : V I → V I → ℝ} (hx : SubtourFeasible x) :
    (∑ A ∈ OddPrice.columns (I := I), cutWeight x A) =
      2 * (Fintype.card I : ℝ) + 2 * vertGapSum x := by
  have hcut (i : I) : cutWeight x (CombGap.column i) =
      4 - 2 * x (i,true) (i,false) := by
    have he : CombGap.column i = {(i,true),(i,false)} := by
      ext ⟨j,b⟩
      cases b <;> simp
    rw [he,TourMoments.cut_pair hx (by simp)]
  rw [OddPrice.columns,sum_image (Set.injOn_of_injective OddPrice.column_injective)]
  simp_rw [hcut]
  unfold vertGapSum
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  have hsum2 : (∑ i : I, 2 * x (i,true) (i,false)) =
      2 * ∑ i : I, x (i,true) (i,false) := by
    calc
      _ = ∑ i : I, x (i,true) (i,false) * 2 :=
        sum_congr rfl fun i _ => mul_comm _ _
      _ = (∑ i : I, x (i,true) (i,false)) * 2 := (Finset.sum_mul _ _ _).symm
      _ = _ := mul_comm _ _
  rw [hsum2]
  ring

/-- A top-edge count bound converts to the priced objective bound. -/
theorem signed_objective_ge_of_top_count {d k : ℕ}
    {m : Finset (V I × V I) → ℝ} (hm : Signed d m)
    (hcard : Fintype.card I = 2*k + 1) (hn : 3 ≤ Fintype.card I)
    {C P : ℝ} (hP : 0 ≤ P) (hCP : C ≤ P)
    (hrelation :
      2 * (∑ e ∈ PrismMatching.topEdges (I := I), m {e}) +
          diagSum (baseProj m) =
        (Fintype.card I : ℝ) + vertGapSum (baseProj m))
    (hcount : (∑ e ∈ PrismMatching.topEdges (I := I), m {e}) ≤
      k + C * vertGapSum (baseProj m)) :
    4 * (Fintype.card I : ℝ) + 1 + 2 * P * Fintype.card I ≤
        objective (PairCyclePrice.cost (OddPrice.columns (I := I)) P)
          (fun u v => m {(u,v)}) ∧
      (objective (PairCyclePrice.cost (OddPrice.columns (I := I)) P)
            (fun u v => m {(u,v)}) =
          4 * (Fintype.card I : ℝ) + 1 + 2 * P * Fintype.card I →
        (∀ i : I, m {((i,true),(i,false))} = 1) ∧
          Tight (OddPrice.columns (I := I)) (fun u v => m {(u,v)})) := by
  let A := vertGapSum (baseProj m)
  let D := diagSum (baseProj m)
  let T := ∑ e ∈ PrismMatching.topEdges (I := I), m {e}
  have hA : 0 ≤ A := vertGapSum_nonneg (baseProj m) hm.base
  have hPone : 0 ≤ P + 1 := by linarith
  have hmul : 0 ≤ (P - C) * A := mul_nonneg (sub_nonneg.mpr hCP) hA
  have hcardR : (Fintype.card I : ℝ) = 2*(k : ℝ) + 1 := by
    exact_mod_cast hcard
  have hD : 1 + (1 - 2*C) * A ≤ D := by
    dsimp only [A,D,T] at hrelation hcount ⊢
    nlinarith [hcardR]
  have hbase := PrismRank.price_identity hm
  have hcuts :
      (∑ B ∈ OddPrice.columns (I := I),
        cutWeight (fun u v => m {(u,v)}) B) =
        2 * (Fintype.card I : ℝ) + 2 * A := by
    simpa [A,baseProj] using column_penalty_eq hm.projection
  rw [PairCyclePrice.objective_cost _ _ hm.base.symm,hcuts,hbase]
  constructor
  · dsimp only [A,D] at hA hmul hD ⊢
    nlinarith [hPone]
  · intro heq
    have hAzero : A = 0 := by
      dsimp only [A,D] at hA hmul hD heq ⊢
      nlinarith
    have hvert : ∀ i : I, m {((i,true),(i,false))} = 1 := by
      intro i
      unfold A vertGapSum baseProj at hAzero
      have hi := (sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (hm.base.le_q (j,true) (j,false)))).mp
          hAzero i (mem_univ i)
      exact (sub_eq_zero.mp hi).symm
    exact ⟨hvert,(OddPrice.tight_iff hn).mpr fun i => by
      have he : CombGap.column i = {(i,true),(i,false)} := by
        ext ⟨j,b⟩
        cases b <;> simp
      rw [he,TourMoments.cut_pair hm.projection (by simp),hvert i]
      norm_num⟩

/-- The SOS top-edge relation supplies the conversion hypothesis. -/
theorem sos_objective_ge_of_top_count {d k : ℕ}
    {m : Finset (V I × V I) → ℝ} (h : SubtourSOS d m)
    (hcard : Fintype.card I = 2*k + 1) (hn : 3 ≤ Fintype.card I)
    {C P : ℝ} (hP : 0 ≤ P) (hCP : C ≤ P)
    (hcount : (∑ e ∈ PrismMatching.topEdges (I := I), m {e}) ≤
      k + C * vertGapSum (baseProj m)) :
    4 * (Fintype.card I : ℝ) + 1 + 2 * P * Fintype.card I ≤
        objective (PairCyclePrice.cost (OddPrice.columns (I := I)) P)
          (fun u v => m {(u,v)}) ∧
      (objective (PairCyclePrice.cost (OddPrice.columns (I := I)) P)
            (fun u v => m {(u,v)}) =
          4 * (Fintype.card I : ℝ) + 1 + 2 * P * Fintype.card I →
        (∀ i : I, m {((i,true),(i,false))} = 1) ∧
          Tight (OddPrice.columns (I := I)) (fun u v => m {(u,v)})) := by
  apply signed_objective_ge_of_top_count h.signed hcard hn hP hCP
  · exact PrismMatching.two_top_sum_add_diagSum_general h
  · exact hcount

/-- At zero price the bound holds for tight vertical edges. -/
theorem signed_tight_objective_ge {d k : ℕ}
    {m : Finset (V I × V I) → ℝ} (hm : Signed d m)
    (hcard : Fintype.card I = 2*k + 1) (hn : 3 ≤ Fintype.card I)
    (hvert : ∀ i : I, m {((i,true),(i,false))} = 1)
    (hrelation :
      2 * (∑ e ∈ PrismMatching.topEdges (I := I), m {e}) +
          diagSum (baseProj m) = Fintype.card I)
    (hcount : (∑ e ∈ PrismMatching.topEdges (I := I), m {e}) ≤ k) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      objective CombGap.cost (fun u v => m {(u,v)}) := by
  have hgap : vertGapSum (baseProj m) = 0 := by simp [vertGapSum,baseProj,hvert]
  have h := signed_objective_ge_of_top_count hm hcard hn
    (C := 0) (P := 0) le_rfl le_rfl (by simpa [hgap] using hrelation) (by simpa using hcount)
  have hcost : PairCyclePrice.cost (OddPrice.columns (I := I)) 0 = CombGap.cost := by
    funext u v
    simp [PairCyclePrice.cost]
  rw [hcost] at h
  norm_num at h ⊢
  exact h.1

/-- The SOS relation gives the tight unpriced variant. -/
theorem sos_tight_objective_ge {d k : ℕ}
    {m : Finset (V I × V I) → ℝ} (h : SubtourSOS d m)
    (hcard : Fintype.card I = 2*k + 1) (hn : 3 ≤ Fintype.card I)
    (hvert : ∀ i : I, m {((i,true),(i,false))} = 1)
    (hcount : (∑ e ∈ PrismMatching.topEdges (I := I), m {e}) ≤ k) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      objective CombGap.cost (fun u v => m {(u,v)}) := by
  apply signed_tight_objective_ge h.signed hcard hn hvert
  · exact PrismMatching.two_top_sum_add_diagSum h hvert
  · exact hcount

#print axioms signed_objective_ge_of_top_count
#print axioms sos_objective_ge_of_top_count
#print axioms signed_tight_objective_ge
#print axioms sos_tight_objective_ge

end

end PrismSquarePrice
