import PortStars.Uniform
import PortStars.Contraction

/-!
# Exact projection of the repair budgets

At capacity one sixth every admitted block has the same threshold
as its quotient. A bound on the block sizes gives a strict saving
which does not depend on the number of expansions.
-/

namespace RailBridge.CycleMixture
open Finset Paired Uniform PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

theorem PairBudget.mono {b c : E → ℝ} (h : PairBudget g b) (hbc : ∀ e, b e ≤ c e) :
    PairBudget g c := by
  obtain ⟨K,_,p,X,hp,ht,he,hb⟩ := h
  exact ⟨K,inferInstance,p,X,hp,ht,he,fun D =>
    (hb D).trans (sum_le_sum fun e _ => hbc e)⟩

/-- Restriction to the links gives the exact test when the internal
capacities pay for all but one edge of each internal set, in sixths. -/
theorem pair_budget_iff [Nonempty V] {b : E → ℝ}
    (hg : Quartic g) (hl : Function.Surjective l) (hr : ∀ i, Responds g (block l i))
    (hb : ∀ i, ∀ P ⊆ inside g (block l i),
      ((P.card - 1 : ℕ) : ℝ) ≤ 6 * ∑ e ∈ P, b e) :
    PairBudget g b ↔ PairBudget (linkGraph g l) (fun e => b e.val) :=
  ⟨fun h => h.contract (connected_of_four_cuts hg.cuts) hl,
    fun h => h.expand hg hl hr hb⟩

theorem sixth_iff [Nonempty V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : ∀ i, PortCondition g (block l i)) :
    PairBudget g (fun _ => 1/6) ↔ PairBudget (linkGraph g l) (fun _ => 1/6) := by
  refine pair_budget_iff hg (port_onto h) (fun i => (h i).responds hg hl) ?_
  intro i P _
  rw [sum_const,nsmul_eq_mul]
  have hp : ((P.card - 1 : ℕ) : ℝ) ≤ P.card := by exact_mod_cast Nat.sub_le P.card 1
  linarith only [hp]

/-- Each block can have up to m internal edges, independently at each depth. -/
theorem strict_expansion [Nonempty V] {m : ℕ} (hm : 0 < m)
    (hd : ∀ v, (star g v).card = 4) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : ∀ i, PortCondition g (block l i))
    (hs : ∀ i, (inside g (block l i)).card ≤ m) :
    Quartic (linkGraph g l) ∧ PairBudget (linkGraph g l) (fun _ => (m - 1 : ℝ)/(6*m)) →
    Quartic g ∧ PairBudget g (fun _ => (m - 1 : ℝ)/(6*m)) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  refine uniform_expansion (b := (m - 1 : ℝ)/(6*m)) hd hl h ?_ (fun i => ?_)
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : 1 - 6 * ((m - 1 : ℝ)/(6*m)) = 1 / m := by field_simp; ring_nf; simp
  rw [he,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp,one_mul]
  exact_mod_cast hs i

open FractionalCuts TSPRealTours

theorem strict_tours [Nontrivial V] {m : ℕ} (hm : 0 < m) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : Quartic g ∧ PairBudget g (fun _ => (m - 1 : ℝ)/(6*m))) (r : V) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (4/3 - 1/(3*m)) * objective c (graphPoint 4 g) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [show (4/3 - 1/(3*m) : ℝ) = 1 + 2*((m - 1 : ℝ)/(6*m)) by field_simp; ring]
  exact budget_tours hl h r

#print axioms pair_budget_iff
#print axioms sixth_iff
#print axioms strict_expansion
#print axioms strict_tours

end
end RailBridge.CycleMixture
