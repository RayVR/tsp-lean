import RankOneForward
import TreePrices

/-!
# Rank-one cuts with a given denominator

One selected degree row gives one unit at each incident edge.
A selected total edge count gives one unit on each edge.
The other selected rows bound the internal edges of a set.
Nonnegativity permits the floor of each coefficient.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

def Denominator (k : ℕ) (x : V → V → ℝ) : Prop :=
  ∀ (L : List (Finset V)) (h : V → ℕ) (b : ℕ), (∀ S ∈ L, large S) →
    objective (fun u v => ((coeff L h b u v / k : ℕ) : ℝ)) x ≤ ((rhs L h b / k : ℕ) : ℝ)

theorem Denominator.proper (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (hc : Denominator k x)
    (L : List (Finset V)) (h : V → ℕ) (b : ℕ)
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) :
    objective (fun u v => ((coeff L h b u v / k : ℕ) : ℝ)) x ≤ ((rhs L h b / k : ℕ) : ℝ) :=
  round_of_tree hx hn hk (tree_of_round hx hn hk hc) L h b hl

/-- One root suffices. The split distances must be even before division by two. -/
theorem denominator_iff_laminar (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (r : V) :
    Denominator k x ↔ ∀ M : Multiset (Finset V),
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) →
      (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      (∀ a b, Even (lengthSum M a b)) →
      ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x := by
  constructor
  · intro h M hm _ he
    exact tree_of_round hx hn hk h M (fun S hs =>
      ⟨(hm S hs).1,fun e => (hm S hs).2 (e.symm ▸ mem_univ _)⟩) he
  intro h L p b hl
  refine round_of_tree hx hn hk ?_ L p b (fun S hs => (hl S hs).proper)
  intro M hm he
  obtain ⟨K,hc,hK,ha,hb,hd⟩ := tree_uncross hx hk r M hm he
  rw [← hc]
  exact (h K hK ha hb).trans hd

#print axioms Denominator.proper
#print axioms denominator_iff_laminar
end
end HalfCuts
