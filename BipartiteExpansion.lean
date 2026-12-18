import JoinClosure
import PortCenters

/-!
# Complete bipartite graphs at the vertices of a multigraph

Each vertex has k ports and h centers. The local coefficient is 2/h.
The coefficient of each external edge stays the same after substitution.
-/

namespace RailBridge.Join

open Finset TSPRealTours

noncomputable section

variable {h k : ℕ} {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {g : E → V × V}

def bipartiteEdges (h k : ℕ) (e : Fin h × Fin k) :
    (Fin h ⊕ Fin k) × (Fin h ⊕ Fin k) := (.inl e.1, .inr e.2)

def bipartiteExpansion (g : E → V × V) (t : E → Fin k × Fin k) (h : ℕ) :=
  expansion g t (fun _ => Fin h ⊕ Fin k) (fun _ => Fin h × Fin k)
    (fun _ => bipartiteEdges h k) (fun _ => Sum.inr)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem bipartite_budget [NeZero h] [NeZero k] (hk : h ≤ k)
    {q : ℝ} (hq : 2 / (h : ℝ) ≤ q)
    (c : (Fin h ⊕ Fin k) → (Fin h ⊕ Fin k) → ℝ)
    (hn : ∀ x y, 0 ≤ c x y) :
    local_bound Sum.inr c
      (q * ∑ e, c (bipartiteEdges h k e).1 (bipartiteEdges h k e).2) := by
  intro M hM
  obtain ⟨D, hD, d, hc, hp, hw⟩ := bipartite_local hk c M hM
  refine ⟨D, hD, d, hc, hp, hw.trans ?_⟩
  rw [Fintype.sum_prod_type]
  exact mul_le_mul_of_nonneg_right hq
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _)

theorem bipartite_expansion_iff [NeZero h] [NeZero k]
    (hk : h ≤ k) (t : E → Fin k × Fin k) (hall : Connected g univ)
    {q : ℝ} (hq : 2 / (h : ℝ) ≤ q) (r : Σ _ : V, Fin h ⊕ Fin k) :
    TourBudget g r.1 (fun _ => q) ↔
      TourBudget (bipartiteExpansion g t h) r (fun _ => q) := by
  haveI : Nontrivial (Σ _ : V, Fin h ⊕ Fin k) :=
    ⟨⟨r.1, .inl 0⟩, ⟨r.1, .inr 0⟩, by simp⟩
  apply uniform_substitution_iff (W := fun _ => Fin h ⊕ Fin k)
    (D := fun _ => Fin h × Fin k) t (fun _ => bipartiteEdges h k) (fun _ => Sum.inr)
    hall (le_trans (by positivity) hq)
  exact fun _ c _ _ hn _ => bipartite_budget hk hq c hn

/-- The ratio threshold is k/(k − 1) when each region has k − 1 centers. -/
theorem regular_expansion_iff {k : ℕ} (hk : 2 ≤ k)
    (t : E → Fin k × Fin k) (hall : Connected g univ)
    {ρ : ℝ} (hρ : (k : ℝ) / (k - 1 : ℝ) ≤ ρ)
    (r : Σ _ : V, Fin (k - 1) ⊕ Fin k) :
    TourBudget g r.1 (fun _ => ρ * (2 / (k : ℝ))) ↔
      TourBudget (bipartiteExpansion g t (k - 1)) r (fun _ => ρ * (2 / (k : ℝ))) := by
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero (k - 1) := ⟨by omega⟩
  apply bipartite_expansion_iff (Nat.sub_le _ _) t hall _ r
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : 0 < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ (2 : ℝ) / k))
  exact le_of_eq (by field_simp; ring)

#print axioms bipartite_expansion_iff
#print axioms regular_expansion_iff

end
end RailBridge.Join
