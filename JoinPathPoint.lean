import JoinPathRegion
import RegularGraphPoint

/-!
# A half-integral point from a path at each vertex

Each path step has weight one. Each external edge has weight one half.
-/

namespace RailBridge.Join

open Finset FractionalCuts CutObjectives

noncomputable section

def pathExpansion {V E : Type} (g : E → V × V) (t : E → Fin 4 × Fin 4)
    (L : V → ℕ) :
    E ⊕ (Σ v, Bool × Fin (L v)) →
      (Σ v, Fin (L v + 1)) × (Σ v, Fin (L v + 1)) :=
  expansion g t (fun v ↦ Fin (L v + 1)) (fun v ↦ Bool × Fin (L v))
    (fun v ↦ pathEdges (L v)) (fun v ↦ pathPorts (L v))

theorem path_expansion_feasible {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (g : E → V × V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (t : E → Fin 4 × Fin 4)
    (hports : ∀ v (q : Fin 4 → ℕ),
      (∑ e, ((if (g e).1 = v then q (t e).1 else 0) +
        (if (g e).2 = v then q (t e).2 else 0))) = ∑ p, q p)
    (L : V → ℕ) :
    SubtourFeasible (graphPoint 4 (pathExpansion g t L)) := by
  apply graphPoint_feasible 4 (by decide)
  · exact expansion_loopless g hg t _ _ (fun v ↦ pathEdges (L v))
      (fun v ↦ pathEdges_loopless (L v)) (fun v ↦ pathPorts (L v))
  · exact expansion_degree g t hports _ _ (fun v ↦ pathEdges (L v))
      (fun v ↦ pathPorts (L v)) (fun v ↦ path_region_degree (L v))
  · exact expansion_boundary (by decide) g hg hcut t hports _ _
      (fun v ↦ pathEdges (L v)) (fun v ↦ pathPorts (L v))
      (fun v ↦ path_region_cut (L v))

theorem path_expansion_cost {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (g : E → V × V) (t : E → Fin 4 × Fin 4) (L : V → ℕ)
    (c : (Σ v, Fin (L v + 1)) → (Σ v, Fin (L v + 1)) → ℝ)
    (hc : ∀ i j, c i j = c j i) :
    objective c (graphPoint 4 (pathExpansion g t L)) =
      (∑ v, ∑ i : Fin (L v), c ⟨v, i.castSucc⟩ ⟨v, i.succ⟩) +
      (1 / 2 : ℝ) * ∑ e,
        c (external g t (fun v ↦ pathPorts (L v)) e).1
          (external g t (fun v ↦ pathPorts (L v)) e).2 := by
  rw [graphPoint_cost 4 (pathExpansion g t L) c hc]
  simp only [pathExpansion, expansion, external, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.sum_bool,
    pathEdges, pathStep]
  have hdouble :
      (∑ v, ((∑ i : Fin (L v), c ⟨v, i.castSucc⟩ ⟨v, i.succ⟩) +
        (∑ i : Fin (L v), c ⟨v, i.castSucc⟩ ⟨v, i.succ⟩))) =
        2 * ∑ v, ∑ i : Fin (L v), c ⟨v, i.castSucc⟩ ⟨v, i.succ⟩ := by
    rw [sum_add_distrib, two_mul]
  rw [hdouble]
  ring

#print axioms path_expansion_feasible
#print axioms path_expansion_cost

end
end RailBridge.Join
