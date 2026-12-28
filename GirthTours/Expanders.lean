import GirthTours.Tours

/-!
# Uniform tour lists at arbitrary even degree

The same tours work for all symmetric metrics. The first
list saves two units divided by the order in the ratio.
A shorter list protects a specified set of edges.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

open TSPRealTours FractionalCuts

variable [Nontrivial V]

theorem expander_tours
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hg : Girth g L) (hL : 3 ≤ L) (hd' : 2 ≤ d)
    (hr : 2 * r < L) (hk : K * (2 * L * (d - 1)) ≤ d ^ r + 2 * (∑ j ∈ range r, d ^ j))
    (hx : Layers.Expands g K)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (o : V) :
    SubtourFeasible (graphPoint (2*d) g) ∧
    (∃ a : Fin (Fintype.card V * L) × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((Fintype.card V : ℝ) * L * d) ≤
        (1 + 2 / (L : ℝ) - 2 / (Fintype.card V : ℝ)) * objective c (graphPoint (2*d) g)) ∧
    ∀ Z : Finset E, Z.card ≤ L * (d - 1) →
    ∃ a : Fin L × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((L : ℝ) * d) ≤
        (1 + 2 / (L : ℝ)) * objective c (graphPoint (2*d) g) -
          2 * (∑ e ∈ Z, c (g e).1 (g e).2) / ((L : ℝ) * d) := by
  have hw := factor_width hl hd hg hL hd' hr hk hx
  obtain ⟨c,hc'⟩ := Join.factor_partition (h := d) (by omega) hl
    (by simpa only [two_mul] using hd) (by simpa only [two_mul] using hc)
  let X (i) := univ.filter fun e => c e = i
  have hu (e) : ∃! i, e ∈ X i :=
    ⟨c e,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun _ he => (mem_filter.mp he).2.symm⟩
  have hX (i) : Two g (X i) := hc' i
  have hall := connected_of_four_cuts (h := g) (fun f hf => le_trans (by omega) (hc f hf))
  have hn : L ≤ Fintype.card V := by
    rw [← card_univ]
    exact hg.lower (hX ⟨0,by omega⟩) univ_nonempty (fun e _ => by simp)
  refine ⟨graphPoint_feasible _ (by omega) g hl hd hc,
    strict_list hu hX hall hw hd' (by omega) hn o,fun Z hz => ?_⟩
  exact protected_list hu hX hall hw hd' (by omega) o Z
    (fun i => (card_le_card sdiff_subset).trans hz)

#print axioms expander_tours

end
end RailBridge.GirthTours
