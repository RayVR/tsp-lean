import TerminalSearch.TierRows
import ManyPairs.Tours

/-!
# One tour list for a connected sequence of price levels
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}


open TSPRealTours FractionalCuts

variable [Nontrivial V] {l : V → ℝ} {r : V} {x : V → V → ℝ}

/-- The support edges in K connect each set of cities up to a given level. -/
def lowerConnected (x : V → V → ℝ) (K : V → V → Prop) (l : V → ℝ) : Prop :=
  ∀ v, ∀ f : V → Bool,
    (∀ i j, l i ≤ l v → l j ≤ l v → 0 < x i j → K i j → f i = f j) →
    ∀ i j, l i ≤ l v → l j ≤ l v → f i = f j

/-- A single list covers all metrics that obey the active edge limits.
The allowance for every other edge depends only on its two ends. -/
theorem half_tier_bound (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (K : V → V → Prop) (hs : ∀ i j, K i j ↔ K j i)
    (hmin : ∀ v, l r ≤ l v) (hj : lowerConnected x K l) (o : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ L : Fin (3*q) → List V, (∀ i, IsTour o (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ p : V → ℝ, (∀ i j, l i ≤ l j → p i ≤ p j) → (∀ v, 0 ≤ p v) →
      (∀ i j, 0 < x i j → K i j → c i j ≤ max (p i) (p j)) →
      (∑ i, pathCost c o (L i) o) ≤ (q : ℝ) *
        (2 * objective c x + objective (fun i j => tierPrice l p (K i j) i j) x - 2 * p r) := by
  classical
  obtain ⟨E,_,g,hg,hl,rfl⟩ := half_quartic hx hh
  let P := univ.filter fun e => K (g e).1 (g e).2
  have hj' (v) : Joins g P (univ.filter fun u => l u ≤ l v) := by
    intro a ha b hb f hf
    refine hj v f ?_ a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
    intro i j hi hj hij hK
    obtain ⟨e,he|he⟩ := support_copy hij
    · simpa [he] using hf e (by simp [P,he,hK,hi,hj])
    simpa [he] using (hf e (by simp [P,he,(hs i j).mp hK,hi,hj])).symm
  obtain ⟨A,R,hr,q,hq,X,he,hc,hf,_,hw⟩ := tier_walks hg hl hmin hj'
  choose L ht hcost using fun i => parity_completion_tour o (he i)
    (show Connected g (X i ∪ (R \ X i)) by rw [union_sdiff_self_eq_union]; exact hc i)
  refine ⟨q,hq,L,ht,?_⟩
  intro c cs cz ct p hm hp hk
  let w (e) := c (g e).1 (g e).2
  let d (i j : V) := tierPrice l p (K i j) i j
  have hd (i j : V) : d i j = d j i := by
    unfold d tierPrice
    rw [propext (hs j i),add_comm]
  have hprice := hw p hm hp w (fun e h => hk _ _ (positive_copy (k := 4) hl e) (mem_filter.mp h).2)
  simp only [P,mem_filter,mem_univ,true_and] at hprice
  refine ((sum_le_sum fun i _ => hcost i c cs cz ct).trans_eq
    (tier_price_sum hr hf w)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [graphPoint_cost _ _ _ cs,graphPoint_cost _ _ _ hd]
  push_cast
  unfold d at *
  unfold w at *
  linarith only [hprice]

#print axioms half_tier_bound



/-- All prices can vary with gaps of a factor of two between levels.
An inactive edge can have any price at or above the sum of its two endpoint prices. -/
theorem half_tier_tours (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (K : V → V → Prop) (hs : ∀ i j, K i j ↔ K j i)
    (hmin : ∀ v, l r ≤ l v) (hj : lowerConnected x K l) (o : V) :
    ∃ q : ℕ, 0 < q ∧ ∃ L : Fin (3*q) → List V, (∀ i, IsTour o (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ p : V → ℝ, (∀ i j, l i ≤ l j → p i ≤ p j) → (∀ v, 0 ≤ p v) →
      (∀ i j, l i < l j → 2 * p i ≤ p j) →
      (∀ i j, 0 < x i j → K i j → c i j = max (p i) (p j)) →
      (∀ i j, 0 < x i j → ¬ K i j → p i + p j ≤ c i j) →
      (∑ i, pathCost c o (L i) o) ≤ (q : ℝ) * (4 * objective c x - 2 * p r) := by
  obtain ⟨q,hq,L,ht,h⟩ := half_tier_bound hx hh K hs hmin hj o
  refine ⟨q,hq,L,ht,?_⟩
  intro c cs cz ct p hm hp hd hk ho
  have hc : objective (fun i j => tierPrice l p (K i j) i j) x ≤ 2 * objective c x := by
    rw [← CutObjectives.objective_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rcases (hx.nonneg i j).eq_or_lt with heq|hpos
    · simp [← heq]
    apply mul_le_mul_of_nonneg_right _ hpos.le
    change tierPrice l p (K i j) i j ≤ 2 * c i j
    by_cases hK : K i j
    · rw [hk i j hpos hK,propext (iff_true_intro hK)]
      exact tier_active l p i j hm hd
    simp only [tierPrice,tierEnd,hK,false_and,if_false]
    linarith only [ho i j hpos hK]
  refine (h c cs cz ct p hm hp (fun i j hij hK => (hk i j hij hK).le)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (Nat.cast_nonneg _)

#print axioms half_tier_tours

end
end RailBridge.Paired
