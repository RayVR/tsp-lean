import PrismSquares
import SquareCompact

namespace PrismSquares
open Finset PrismForest SubtourSquares FractionalCuts LiftedSubtour TourHull

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A tour of the odd prism gives a feasible moment sequence at each order. -/
theorem tour_point {k : ℕ} (hk : Fintype.card I = 2*k+1) (hk1 : 1 ≤ k)
    (P : ℝ) (d : ℕ) :
    ∃ x ∈ SubtourSquares.projection (V := V I) d OddPrice.columns,
      objective (PairCyclePrice.cost OddPrice.columns P) x = OddPrice.value (I := I) k k P := by
  obtain ⟨r,l,ht,he,hc⟩ := OddPrice.tour_attainment hk (by omega) P
  have hn : 3 ≤ Fintype.card (V I) := by
    simp only [V,Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨x,h01,hm,hcut,ho⟩ := TourMoments.exists_signed_tour_point hn ht
  have hx : feasible 1 x := by
    have h := (hm 0).base
    have eq : (fun u v => TourMoments.moment x {(u,v)}) = x := by
      funext u v
      simpa using TourMoments.moment_insert_one h01 ∅ u v
    rwa [eq] at h
  have htight : Tight OddPrice.columns x := by
    intro A hA _ _
    rw [hcut,hc A hA]
    norm_num
  refine ⟨x,⟨htight,pointMoments x,pointMoments_subtourSOS x hx h01 d,?_⟩,?_⟩
  · funext u v
    simp [pointMoments]
  · exact (ho _ (PairCyclePrice.cost_symm _ P)).trans he

/-- A single positive margin separates the two relaxations for all nonnegative column prices. -/
theorem uniform_separation {k d : ℕ} (hk : Fintype.card I = 2*k+1)
    (hlo : k ≤ 2*d) (hhi : d < k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : ℝ, 0 ≤ P →
      let c := PairCyclePrice.cost (OddPrice.columns (I := I)) P
      let v := 4 * (Fintype.card I : ℝ) + 2 * P * Fintype.card I
      (∀ m : Finset (V I × V I) → ℝ, Signed d m →
        v ≤ objective c (fun u w => m {(u,w)})) ∧
      (∃ m : Finset (V I × V I) → ℝ, Signed d m ∧
        objective c (fun u w => m {(u,w)}) = v) ∧
      (∃ m : Finset (V I × V I) → ℝ, SubtourSOS 0 m ∧
        objective c (fun u w => m {(u,w)}) = v) ∧
      ∀ m : Finset (V I × V I) → ℝ, SubtourSOS d m →
        v + ε ≤ objective c (fun u w => m {(u,w)}) := by
  have hn : 3 ≤ Fintype.card I := by omega
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne : (SubtourSquares.projection (V := V I) d ∅).Nonempty := by
    obtain ⟨x,hx,_⟩ := tour_point hk (by omega) 0 d
    exact ⟨x,by simp [Tight],hx.2⟩
  obtain ⟨ε,hε,hbound⟩ := exists_uniform_margin CombGap.cost (4 * (Fintype.card I : ℝ))
    hne (by
      rintro x ⟨_,m,hm,rfl⟩
      exact squares_strict hk (by omega) hlo hm)
  refine ⟨ε,hε,?_⟩
  intro P hP c v
  obtain ⟨m,⟨hm,hcol⟩,hobj⟩ := (PrismRank.tight_levels hk hn d).2
  have hprice : objective c (fun u w => m {(u,w)}) = v := by
    have hsum : (∑ A ∈ OddPrice.columns (I := I), cutWeight (fun u w => m {(u,w)}) A) =
        2 * (Fintype.card I : ℝ) := by
      calc
        _ = ∑ _A ∈ OddPrice.columns (I := I), (2 : ℝ) := by
          apply sum_congr rfl
          intro A hA
          obtain ⟨i,_,rfl⟩ := mem_image.mp hA
          exact hcol i
        _ = _ := by simp [mul_comm]
    dsimp only [c]
    rw [PairCyclePrice.objective_cost _ _ hm.base.symm,hobj,hsum]
    simp only [v,hhi,if_true]
    ring
  refine ⟨?_,⟨m,hm,hprice⟩,?_,?_⟩
  · intro m' hs
    have h := mul_le_mul_of_nonneg_left (OddPrice.penalty_lower hn hs) hP
    dsimp only [c,v]
    rw [PairCyclePrice.objective_cost _ _ hs.base.symm]
    linarith [CombGap.lp_lower hs.projection]
  · obtain ⟨m',hs,he⟩ := (SquareProjection.subtourSOS_zero_projection_iff _).mpr hm.base
    refine ⟨m',hs,?_⟩
    rw [show (fun u w => m' {(u,w)}) = (fun u w => m {(u,w)}) from funext fun u => funext (he u)]
    exact hprice
  · intro m' hs
    have h := mul_le_mul_of_nonneg_left (OddPrice.penalty_lower hn hs.signed) hP
    have hb := hbound _ ⟨by simp [Tight],m',hs,rfl⟩
    dsimp only [c,v]
    rw [PairCyclePrice.objective_cost _ _ hs.signed.base.symm]
    linarith

#print axioms tour_point
#print axioms uniform_separation
end PrismSquares
