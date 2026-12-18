import OrientedTurn

/-!
# Turns for an alternating fractional cycle

Use the unit matching as one arm. The second arm uses the heavier
matching and one orientation of the fractional cycle.
-/

namespace FundamentalMatch
open FractionalCuts Finset
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M H L : W → W} {F : Equiv.Perm W} {a : ℝ}

/-- Each light edge has a positive contribution at only one end. -/
def cycleFlow (H : W → W) (F : Equiv.Perm W) (a : ℝ) : Matrix W W ℝ :=
  Matrix.of fun v i => (1 - 2*a) * (if i = H v then 1 else 0) + 2*a * F.permMatrix ℝ v i

theorem cycleFlow_stochastic (hH : IsMatching H) (F : Equiv.Perm W)
    (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    cycleFlow H F a ∈ doublyStochastic ℝ W := by
  have hm : cycleFlow H F a =
      (1 - 2*a) • (hH.1.toPerm H).permMatrix ℝ + (2*a) • F.permMatrix ℝ := by
    ext i j
    simp [cycleFlow,Equiv.toPEquiv_apply,eq_comm]
  rw [hm]
  exact convex_doublyStochastic permMatrix_mem_doublyStochastic
    permMatrix_mem_doublyStochastic (by linarith) (by linarith) (by ring)

omit [Fintype W] in
theorem cycleFlow_point (M : W → W) (hH : IsMatching H)
    (he : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ)) (a : ℝ) :
    pairPoint M (cycleFlow H F a) = table M H L a := by
  funext i j
  have heq : i = H j ↔ j = H i := eq_comm.trans hH.1.eq_iff
  have hu : F.permMatrix ℝ i j + F.permMatrix ℝ j i =
      (if j = H i then (1 : ℝ) else 0) + (if j = L i then 1 else 0) := by
    rw [he]
    simp [permEdge,Equiv.toPEquiv_apply]
  simp only [pairPoint,table,cycleFlow,Matrix.of_apply,if_congr heq rfl rfl]
  split_ifs at hu ⊢ <;> linear_combination a * hu

omit [Fintype W] in
theorem fractional_successor
    (he : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ)) (v : W) : F v = H v ∨ F v = L v := by
  by_contra! h
  have hf := he v (F v)
  simp [permEdge,h.1,h.2] at hf
  split_ifs at hf <;> norm_num at hf

omit [Fintype W] in
theorem cycleFlow_turns (M H : W → W) (F : Equiv.Perm W) (a : ℝ)
    (hMH : ∀ v, M v ≠ H v) (hMF : ∀ v, M v ≠ F v) (v i j : W) :
    pairTurns M (cycleFlow H F a) v i j / 3 =
      (1 - 2*a) * circleTurn M H v i j + 2*a * circleTurn M F v i j := by
  rw [circleTurn_eq M F (fun p => (hMF p).symm)]
  by_cases hi : i = M v
  · subst i
    simp [circleTurn,pairTurns,cycleFlow,hMH v,hMF v,Equiv.toPEquiv_apply,
      Ne.symm (hMF v)]
    split_ifs <;> ring
  by_cases hj : j = M v
  · subst j
    simp [circleTurn,pairTurns,cycleFlow,hMH v,hMF v,Equiv.toPEquiv_apply,
      Ne.symm (hMF v)]
    split_ifs <;> ring
  simp [pairTurns,circleTurn,hi,hj]

/-- The stated choice gives triples at four thirds for each fractional weight. -/
theorem cycleFlow_projection (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ v, M v ≠ H v) (hML : ∀ v, M v ≠ L v)
    (ha : 0 ≤ a) (hb : a ≤ 1/2)
    (hx : SubtourFeasible (table M H L a))
    (he : ∀ v i, (if i = H v then (1:ℝ) else 0) + (if i = L v then 1 else 0) =
      (permEdge F v i : ℝ)) :
    let T := fun v i j => (1 - 2*a) * circleTurn M H v i j + 2*a * circleTurn M F v i j
    let U := symmetrizeTurns (pairTurns M (cycleFlow H F a))
    TripleWeights U ∧
    residual (fun i j => 4/3 * table M H L a i j) T = used U ∧
    ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) →
      (∀ v, c (M v) (H v) ≤ c v (M v) + c v (H v)) →
      (∀ v, c (M v) (F v) ≤ c v (M v) + c v (F v)) →
        objective c (used U) ≤ 4/3 * objective c (table M H L a) := by
  intro T U
  have hMF (v : W) : M v ≠ F v := by
    rcases fractional_successor he v with h|h
    · exact h ▸ hMH v
    · exact h ▸ hML v
  have hF (v : W) : F v ≠ v := by
    rcases fractional_successor he v with h|h
    · rw [h]; exact hH.2 v
    · rw [h]; exact hL.2 v
  have hd (v : W) : cycleFlow H F a v v = 0 := by
    simp [cycleFlow,Equiv.toPEquiv_apply, Ne.symm (hH.2 v), hF v, Ne.symm (hF v)]
  have hz (v : W) : cycleFlow H F a v (M v) = 0 := by
    simp [cycleFlow,Equiv.toPEquiv_apply,hMH v,hMF v,Ne.symm (hMF v)]
  have hA := cycleFlow_stochastic hH F ha hb
  have hp := cycleFlow_point M hH he a
  have ht : T = fun v i j => pairTurns M (cycleFlow H F a) v i j / 3 :=
    funext fun v => funext fun i => funext fun j =>
      (cycleFlow_turns M H F a hMH hMF v i j).symm
  rw [← hp,ht]
  refine ⟨(pairTurns_iff hM hA hd hz).mpr (hp.symm ▸ hx),pairTurns_residual hM hA,?_⟩
  intro c hc h₁ h₂
  apply pairTurns_cost hM hA c hc
  intro v i hi
  by_cases hh : i = H v
  · rw [hh]; exact h₁ v
  by_cases hf : i = F v
  · rw [hf]; exact h₂ v
  simp [cycleFlow,Equiv.toPEquiv_apply,hh,hf,Ne.symm hf] at hi

#print axioms cycleFlow_projection

end
end FundamentalMatch
