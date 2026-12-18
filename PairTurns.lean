import PairOrientation

/-!
# The unit matching as one arm of each turn

The second arm follows a directed fractional edge. The symmetric average
of the triples is the residual at four thirds.
-/

namespace FundamentalMatch

open FractionalCuts Finset
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M : W → W} {A : Matrix W W ℝ}

/-- Pair each directed weight with the edge of the unit matching. -/
def pairTurns (M : W → W) (A : Matrix W W ℝ) (v i j : W) : ℝ :=
  (if i = M v then A v j else 0) + if j = M v then A v i else 0

theorem pairTurns_nonneg (M : W → W) (hA : A ∈ doublyStochastic ℝ W)
    (v i j : W) : 0 ≤ pairTurns M A v i j := by
  have hx := hA.1 v i
  have hy := hA.1 v j
  unfold pairTurns
  split_ifs <;> positivity

omit [Fintype W] in
theorem pairTurns_symm (M : W → W) (A : Matrix W W ℝ) (v i j : W) :
    pairTurns M A v i j = pairTurns M A v j i := add_comm _ _

omit [Fintype W] in
theorem pairTurns_mass (M : W → W) (A : Matrix W W ℝ) (S : Finset W) :
    tripleMass (pairTurns M A) S = 2 * crossWeight A (completePairs M S) S := by
  have hr (v : W) : (∑ i ∈ S, ∑ j ∈ S, pairTurns M A v i j) =
      2 * (if M v ∈ S then ∑ i ∈ S, A v i else 0) := by
    simp only [pairTurns,sum_add_distrib]
    rw [sum_comm (s := S) (t := S) (f := fun i j => if j = M v then A v i else 0)]
    by_cases hv : M v ∈ S <;> simp [sum_ite_irrel,two_mul,hv]
  simp only [tripleMass,hr,← mul_sum,crossWeight,completePairs,sum_filter]

theorem pairTurns_arm (M : W → W) (hA : A ∈ doublyStochastic ℝ W) (v i : W) :
    used (pairTurns M A) v i = (if i = M v then 1 else 0) + A v i := by
  simp [used,pairTurns,sum_add_distrib,sum_ite_irrel,sum_row_of_mem_doublyStochastic hA]

theorem pairTurns_joined (hM : IsMatching M) (A : Matrix W W ℝ) (i j : W) :
    joined (pairTurns M A) i j = A (M i) j + A (M j) i := by
  have he (u v : W) : u = M v ↔ v = M u := eq_comm.trans hM.1.eq_iff
  unfold joined pairTurns
  simp only [sum_add_distrib,he i,he j]
  simp

theorem pairTurns_arms (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W) (v i : W) :
    used (pairTurns M A) v i + used (pairTurns M A) i v = 2 * pairPoint M A v i := by
  have he : v = M i ↔ i = M v := eq_comm.trans hM.1.eq_iff
  rw [pairTurns_arm M hA,pairTurns_arm M hA,pairPoint,if_congr he rfl rfl]
  ring

/-- The matching cuts are also the necessary and sufficient triple conditions. -/
theorem pairTurns_iff (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W)
    (hd : ∀ i, A i i = 0) (hz : ∀ i, A i (M i) = 0) :
    TripleWeights (symmetrizeTurns (pairTurns M A)) ↔ SubtourFeasible (pairPoint M A) := by
  rw [pairPoint_feasible_iff hM hA hd]
  constructor
  · intro hu S hn hp hc
    obtain ⟨v,hv⟩ := hn
    have hs : 2 ≤ S.card := one_lt_card.mpr ⟨v,hv,M v,(hc v).mpr hv,Ne.symm (hM.2 v)⟩
    have h := hu.sparse S hs hp
    have he : completePairs M S = S := filter_true_of_mem fun i hi => (hc i).mpr hi
    rw [tripleMass_symmetrizeTurns,pairTurns_mass,he] at h
    linarith
  intro hc
  refine oriented_triple_weights (pairTurns_nonneg M hA) (pairTurns_symm M A) ?_ ?_ ?_ ?_ ?_
  · intro v i
    by_cases hi : i = M v <;> simp [pairTurns,hi,hz]
  · intro v i
    simp [pairTurns,hd,Ne.symm (hM.2 v)]
  · intro v
    simp [pairTurns_arm M hA,sum_add_distrib,sum_row_of_mem_doublyStochastic hA]
    norm_num
  · intro v
    have he (i : W) : v = M i ↔ i = M v := eq_comm.trans hM.1.eq_iff
    simp [pairTurns_arm M hA,sum_add_distrib,he,sum_col_of_mem_doublyStochastic hA]
    norm_num
  · intro S hs hp
    rw [pairTurns_mass]
    exact mul_le_mul_of_nonneg_left (complete_pair_mass hM hA hc S hs hp) (by norm_num)

/-- The turns of weight one third give the symmetric triple projection. -/
theorem pairTurns_residual (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W) :
    residual (fun i j => 4/3 * pairPoint M A i j) (fun v i j => pairTurns M A v i j / 3) =
      used (symmetrizeTurns (pairTurns M A)) := by
  funext i j
  rw [used_symmetrizeTurns (pairTurns_symm M A)]
  have h := pairTurns_arms hM hA i j
  simp only [FractionalCuts.residual,used,joined, ← sum_div]
  unfold used at h
  linarith

/-- The sum of the two rows in each pair gives all weights for the projected edges. -/
theorem pairTurns_edge (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W) (i j : W) :
    3 * used (symmetrizeTurns (pairTurns M A)) i j =
      2 * (if j = M i then 1 else 0) + (A i j + A (M i) j) + (A j i + A (M j) i) := by
  rw [used_symmetrizeTurns (pairTurns_symm M A), pairTurns_arms hM hA, pairTurns_joined hM,
    pairPoint]
  ring

#print axioms pairTurns_iff
#print axioms pairTurns_residual
#print axioms pairTurns_edge

end
end FundamentalMatch
