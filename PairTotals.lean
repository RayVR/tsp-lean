import FlowInterval

/-!
# Total arm weights on a unit matching

The two ends of an edge can use different amounts of that edge.
If the sum is two thirds of the edge weight, each turn must
contain the unit edge at its center.
-/

namespace FundamentalMatch
open Finset FractionalCuts
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M H L : W → W} {F : Equiv.Perm W} {a : ℝ}
variable {x : W → W → ℝ} {T : W → W → W → ℝ}

private theorem arm_cap
    (hn : ∀ v i j, 0 ≤ T v i j) (hs : ∀ v i j, T v i j = T v j i)
    (hd : ∀ v i, T v i i = 0) (hr : ∀ v, ∑ i, used T v i = 2/3)
    (v m : W) : used T v m ≤ 1/3 ∧
      (used T v m = 1/3 → ∀ j, j ≠ m → used T v j = T v m j) := by
  let d (j : W) := used T v j - T v m j - (if j = m then used T v m else 0)
  have h (j : W) : 0 ≤ d j := by
    by_cases hj : j = m
    · simp [d,hj,hd]
    have he : T v m j ≤ used T v j := by
      rw [hs]
      exact single_le_sum (fun i _ => hn v j i) (mem_univ m)
    simpa [d,hj] using sub_nonneg.mpr he
  have ht : ∑ j, d j = 2/3 - 2 * used T v m := by
    simp only [d,sum_sub_distrib,hr,sum_ite_eq',mem_univ,if_true]
    unfold used
    ring
  have hp := sum_nonneg (s := univ) fun j _ => h j
  refine ⟨by linarith,?_⟩
  intro he j hj
  have he' : ∑ j, d j = 0 := by linarith
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp he' j (mem_univ _)
  simpa [d,hj,sub_eq_zero] using hz

/-- The turns with the matching edge give the directed weights. -/
theorem pairTurns_of_totals (hM : IsMatching M) (hx : SubtourFeasible x)
    (hu : ∀ v, x v (M v) = 1)
    (hn : ∀ v i j, 0 ≤ T v i j) (hs : ∀ v i j, T v i j = T v j i)
    (hd : ∀ v i, T v i i = 0) (hr : ∀ v, ∑ i, used T v i = 2/3)
    (he : ∀ v i, used T v i + used T i v = 2/3 * x v i) :
    ∃ A ∈ doublyStochastic ℝ W, pairPoint M A = x ∧
      T = fun v i j => pairTurns M A v i j / 3 := by
  have hm (v : W) : used T v (M v) = 1/3 := by
    have h := he v (M v)
    rw [hu] at h
    linarith [(arm_cap hn hs hd hr v (M v)).1,(arm_cap hn hs hd hr (M v) v).1]
  have hj (v j) (h : j ≠ M v) : used T v j = T v (M v) j :=
    (arm_cap hn hs hd hr v (M v)).2 (hm v) j h
  let A : Matrix W W ℝ := Matrix.of fun v j => 3 * T v (M v) j
  have hrow (v : W) : ∑ j, A v j = 1 := by
    simp only [A, Matrix.of_apply, ← mul_sum]
    have := hm v
    unfold used at this
    linarith
  have hi (v i : W) : 3 * used T v i = (if i = M v then 1 else 0) + A v i := by
    by_cases h : i = M v
    · subst i
      simp [hm,A,hd]
    simp [A,h,hj v i h]
  have hc (i : W) : ∑ v, A v i = 1 := by
    have hh := sum_congr (s₁ := univ) rfl (fun v _ => he i v)
    rw [sum_add_distrib,hr,← mul_sum,hx.row_sum] at hh
    have hk (v : W) : i = M v ↔ v = M i := eq_comm.trans hM.1.eq_iff
    have hf := sum_congr (s₁ := univ) rfl (fun v _ => hi v i)
    simp only [hk,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] at hf
    linarith
  have hA : A ∈ doublyStochastic ℝ W :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun v i => mul_nonneg (by norm_num) (hn v (M v) i), hrow,hc⟩
  refine ⟨A,hA,?_,?_⟩
  · funext i j
    have hp := pairTurns_arms hM hA i j
    rw [pairTurns_arm M hA,pairTurns_arm M hA,← hi,← hi] at hp
    linarith [he i j]
  funext v i j
  by_cases huv : i = M v
  · subst i
    simp [pairTurns,A,hd]
  by_cases hvj : j = M v
  · subst j
    rw [hs v i (M v)]
    simp [pairTurns,A,hd,huv]
  have hz : ∑ j ∈ univ.erase (M v), T v i j = 0 := by
    have h := hj v i huv
    rw [used, ← add_sum_erase _ _ (mem_univ (M v)),hs v i (M v)] at h
    linarith
  have hzero := (sum_eq_zero_iff_of_nonneg (fun k _ => hn v i k)).mp hz j
    (mem_erase.mpr ⟨hvj,mem_univ _⟩)
  simp [pairTurns,huv,hvj,hzero]

/-- On a single fractional cycle the set of arrays with fixed edge totals is one segment. -/
theorem cycle_turns_iff
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ v, M v ≠ H v) (hML : ∀ v, M v ≠ L v) (hne : ∀ v, H v ≠ L v)
    (hF : F.IsCycleOn Set.univ)
    (hf : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ))
    (ha : 0 < a) (hb : a ≤ 1/2) (hx : SubtourFeasible (table M H L a)) (r : W) :
    ((∀ v i j, 0 ≤ T v i j) ∧ (∀ v i j, T v i j = T v j i) ∧
     (∀ v i, T v i i = 0) ∧ (∀ v, ∑ i, used T v i = 2/3) ∧
     (∀ v i, used T v i + used T i v = 2/3 * table M H L a v i)) ↔
    ∃ s ∈ Set.Icc (0:ℝ) 1, T = fun v i j =>
      pairTurns M (s • cycleFlow H F a + (1-s) • cycleFlow H F.symm a) v i j / 3 := by
  have hu : ∀ v, table M H L a v (M v) = 1 := table_M a hMH hML
  constructor
  · rintro ⟨hn,hs,hd,hr,he⟩
    obtain ⟨A,hA,hp,ht⟩ := pairTurns_of_totals hM hx hu hn hs hd hr he
    obtain ⟨s,hsc,h⟩ := (cycleFlow_interval M hH hL hne hF hf ha hb r A).mp ⟨hA,hp⟩
    exact ⟨s,hsc,h ▸ ht⟩
  rintro ⟨s,hsc,rfl⟩
  let A := s • cycleFlow H F a + (1-s) • cycleFlow H F.symm a
  obtain ⟨hA,hp⟩ := (cycleFlow_interval M hH hL hne hF hf ha hb r A).mpr ⟨s,hsc,rfl⟩
  have hz (v : W) : A v (M v) = 0 := by
    have h := congrFun (congrFun hp v) (M v)
    rw [hu,pairPoint,if_pos rfl] at h
    linarith [hA.1 v (M v),hA.1 (M v) v]
  have hused (v i : W) : used (fun v i j => pairTurns M A v i j / 3) v i =
      used (pairTurns M A) v i / 3 := by simp only [used,← sum_div]
  refine ⟨?_,fun v i j => congrArg (· / 3) (pairTurns_symm M A v i j),?_,?_,?_⟩
  · intro v i j
    exact div_nonneg (pairTurns_nonneg M hA v i j) (by norm_num)
  · intro v i
    change pairTurns M A v i i / 3 = 0
    by_cases hi : i = M v <;> simp [pairTurns,hi,hz]
  · intro v
    change (∑ i, used (fun v i j => pairTurns M A v i j / 3) v i) = _
    simp only [hused,← sum_div,pairTurns_arm M hA,sum_add_distrib,
      sum_row_of_mem_doublyStochastic hA,sum_ite_eq',mem_univ,if_true]
    norm_num
  intro v i
  rw [hused,hused,← add_div,pairTurns_arms hM hA,hp]
  ring

#print axioms cycle_turns_iff

#print axioms pairTurns_of_totals

end
end FundamentalMatch
