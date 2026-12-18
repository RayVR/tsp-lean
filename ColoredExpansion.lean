import JoinExpandedGraph
import RegularRegion
import RegularGraphPoint

/-!
# Two colors on a regular expansion

Each port has the color of its base vertex. Each center has the other color.
The expansion has degree k and all proper cuts have at least k edges.
-/

namespace RailBridge.Join

open Finset FractionalCuts

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : ℕ}

theorem expansion_feasible (hk : 2 ≤ k)
    (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → k ≤ boundary g f)
    (t : E → Fin k × Fin k)
    (hp : ∀ v (q : Fin k → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p) :
    SubtourFeasible (graphPoint k (bipartiteExpansion g t (k - 1))) := by
  have hk0 : 0 < k := by omega
  refine graphPoint_feasible k hk0 _ ?_ ?_ ?_
  · exact expansion_loopless g hg t (fun _ => Fin (k-1) ⊕ Fin k)
      (fun _ => Fin (k-1) × Fin k) (fun _ => bipartiteEdges (k-1) k)
      (fun _ _ => Sum.inl_ne_inr) (fun _ => Sum.inr)
  · exact expansion_degree g t hp (fun _ => Fin (k-1) ⊕ Fin k)
      (fun _ => Fin (k-1) × Fin k) (fun _ => bipartiteEdges (k-1) k)
      (fun _ => Sum.inr) (fun _ => region_degree hk)
  · exact expansion_boundary hk0 g hg hc t hp (fun _ => Fin (k-1) ⊕ Fin k)
      (fun _ => Fin (k-1) × Fin k) (fun _ => bipartiteEdges (k-1) k)
      (fun _ => Sum.inr) (fun _ => region_cut hk)

omit [DecidableEq E] in
theorem expansion_colors (t : E → Fin k × Fin k) (z : V → Bool)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) :
    ∃ a : (Σ _ : V, Fin (k - 1) ⊕ Fin k) → Bool,
      ∀ i j, a i = a j → graphPoint k (bipartiteExpansion g t (k - 1)) i j = 0 := by
  let a : (Σ _ : V, Fin (k - 1) ⊕ Fin k) → Bool :=
    fun i => Sum.elim (fun _ => !(z i.1)) (fun _ => z i.1) i.2
  let G := bipartiteExpansion g t (k - 1)
  have opposite : ∀ e, a (G e).1 ≠ a (G e).2 := by
    rintro (e | ⟨v,e⟩)
    · exact hz e
    · change (!(z v)) ≠ z v
      cases z v <;> decide
  refine ⟨a, fun i j hij => ?_⟩
  change graphPoint k G i j = 0
  unfold graphPoint
  refine mul_eq_zero_of_right _ (sum_eq_zero fun e _ => ?_)
  have h₁ : ¬(i = (G e).1 ∧ j = (G e).2) := by
    rintro ⟨rfl,rfl⟩
    exact opposite e hij
  have h₂ : ¬(i = (G e).2 ∧ j = (G e).1) := by
    rintro ⟨rfl,rfl⟩
    exact opposite e hij.symm
  simp [edgeInd, h₁, h₂]

omit [DecidableEq E] in
theorem expansion_cost (t : E → Fin k × Fin k) (c : V → V → ℝ)
    (hs : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0) :
    objective (fun i j => c i.1 j.1) (graphPoint k (bipartiteExpansion g t (k - 1))) =
      (2 / (k : ℝ)) * ∑ e, c (g e).1 (g e).2 := by
  rw [graphPoint_cost _ _ _ (fun _ _ => hs _ _)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, bipartiteExpansion, expansion,
    external, hd, sum_const_zero, add_zero]

#print axioms expansion_feasible
#print axioms expansion_colors
#print axioms expansion_cost

end
end RailBridge.Join
