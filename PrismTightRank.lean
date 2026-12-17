import PrismRank
import PrismTightPrice

namespace PrismRank
open Finset FractionalCuts LiftedSubtour PrismForest PrismPrice
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem column_tight_iff {m : Finset (V I × V I) → ℝ} {d : ℕ}
    (h : Signed d m) (i : I) :
    cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2 ↔
      m {((i,true),(i,false))} = 1 := by
  have he : CombGap.column i = {(i,true),(i,false)} := by
    ext ⟨j,b⟩
    cases b <;> simp
  rw [he,TourMoments.cut_pair h.projection (by simp)]
  constructor <;> intro heq <;> linarith

/-- Each unit of missing vertical weight costs two units.
Each diagonal between different columns adds one unit. -/
theorem price_identity {d : ℕ} {m : Finset (V I × V I) → ℝ} (hm : Signed d m) :
    objective CombGap.cost (fun u v => m {(u,v)}) =
      4 * (Fintype.card I : ℝ) + 2 * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have he := PrismPrice.cost_eq 1 3 (baseProj m) hm.base
  norm_num [objective,CombGap.cost,baseProj,mul_ite] at he ⊢
  exact he

/-- All optimum projections at the high level use each vertical edge.
The diagonal weights sum to one. -/
theorem high_level_columns {k d : ℕ} (hk : Fintype.card I = 2*k + 1) (hd : 2*k ≤ d)
    {m : Finset (V I × V I) → ℝ} (hm : Signed d m)
    (he : objective CombGap.cost (fun u v => m {(u,v)}) = 4 * (Fintype.card I : ℝ) + 1) :
    (∀ i : I, cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2) ∧
      diagSum (baseProj m) = 1 := by
  have hsum : 1 ≤ vertGapSum (baseProj m) + diagSum (baseProj m) := by
    simpa [vertGapSum,diagSum,baseProj,sum_add_distrib] using
      PrismDefect.defect_ge_one m k true hk hm.normalized (hm.mono hd).tests
  rw [price_identity hm] at he
  have hn := vertGapSum_nonneg (baseProj m) hm.base
  have hz : vertGapSum (baseProj m) = 0 := by linarith
  refine ⟨?_,by linarith⟩
  intro i
  apply (column_tight_iff hm i).mpr
  unfold vertGapSum at hz
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (hm.base.le_q (j,true) (j,false)))).mp hz i (mem_univ _)
  exact (sub_eq_zero.mp hi).symm

/-- With the column cuts tight, the relaxation has only two optimum values.
For `p = 2*k + 1`, the first exact level is `k`. -/
theorem tight_levels {k : ℕ} (hk : Fintype.card I = 2*k + 1) (hn : 3 ≤ Fintype.card I)
    (d : ℕ) :
    let p : ℝ := Fintype.card I
    let value := 4*p + if d < k then 0 else 1
    let tight := fun m : Finset (V I × V I) → ℝ =>
      Signed d m ∧ ∀ i : I, cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2
    (∀ m, tight m → value ≤ objective CombGap.cost (fun u v => m {(u,v)})) ∧
      ∃ m, tight m ∧ objective CombGap.cost (fun u v => m {(u,v)}) = value := by
  intro p value tight
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hl : d < k
  · have hval : value = 4*p := by simp [value,hl]
    rw [hval]
    have hl' : 2*d+3 ≤ Fintype.card I := by omega
    obtain ⟨hm,he⟩ := signed_optimum hl'
    exact ⟨fun _ h => CombGap.lp_lower h.1.projection,
      moment,⟨hm,moment_column_cuts hl'⟩,he⟩
  · have hval : value = 4*p + 1 := by simp [value,hl]
    rw [hval]
    constructor
    · rintro m ⟨hm,hcol⟩
      exact PrismTightPrice.objective_ge m k hk hm.normalized
        (fun i => (column_tight_iff hm i).mp (hcol i)) (hm.mono (by omega)).tests
    · obtain ⟨m,hm,he⟩ := PrismAttainment.signed_objective_at_bound
        (I := I) ⟨k,by omega⟩ hn (max d (2*k))
      exact ⟨m,⟨hm.mono (le_max_left _ _),
        (high_level_columns hk (le_max_right _ _) hm he).1⟩,he⟩

#print axioms high_level_columns
#print axioms tight_levels
end PrismRank
