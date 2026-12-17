import UniformLayers
import DirectedNPlus
import BalancedGap

/-!
# Directed tour gaps for three hierarchies

A strict gap in the balanced LP gives the same strict gap for three standard directed systems.
The levels grow linearly for Sherali–Adams and Lovász–Schrijver with a positive semidefinite matrix.
The sum-of-squares order grows as the square root of the number of cities.
-/

namespace DirectedGap
open TSPRealTours

/-- Some directed metric has a point of the balanced LP below the specified ratio. -/
def BalancedGap (ρ : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (c x : V → V → ℝ),
    (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
    (∀ u v w, c u w ≤ c u v + c v w) ∧ ATbal 1 x ∧
    ∀ a l, IsTour a l → ρ * (∑ u, ∑ v, c u v * x u v) < pathCost c a l a

/-- The three lifts share the same table and agree at each shared degree. -/
def StandardGaps (ρ : ℝ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (c : V → V → ℝ),
      N ≤ Fintype.card V ∧
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
      (∀ u v w, c u w ≤ c u v + c v w) ∧
      ∀ t r : ℕ, 1 ≤ r → K*t ≤ Fintype.card V → K*r^2 ≤ Fintype.card V →
        ∃ y z : Finset (V × V) → ℝ,
          DirectedSA t y ∧ DirectedSOS r z ∧ NPlus t 1 (fun u v => y {(u,v)}) ∧
          (∀ U, U.card ≤ t+1 → U.card ≤ 2*r → y U = z U) ∧
          0 < (∑ u, ∑ v, c u v * y {(u,v)}) ∧
          ∀ a l, IsTour a l → ρ * (∑ u, ∑ v, c u v * y {(u,v)}) < pathCost c a l a

theorem standard_of_balanced {ρ : ℝ} (hρ : 0 ≤ ρ) (h : BalancedGap ρ) : StandardGaps ρ := by
  classical
  obtain ⟨V,iV,nV,c,x,h0,h1,htri,hx,hgap⟩ := h
  obtain ⟨E,iE,dE,nE,s,B,A,σ,π,_,hB,_,hfam⟩ := copy_family hρ c h0 h1 htri x hx hgap
  have hE : 0 < Fintype.card E := Fintype.card_pos
  refine ⟨Fintype.card E * B, Nat.mul_pos hE (by omega),?_⟩
  intro N
  let L := N+3
  letI : NeZero L := ⟨by dsimp [L]; omega⟩
  letI : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.mpr (by dsimp [L]; omega)
  let b := DirectedProjection.cost (fun u : E × Fin L => s u.1) c
    ((A:ℝ) * Fintype.card (E × Fin L))
  obtain ⟨hb0,hb1,hbt,hall⟩ := hfam L (by omega)
  refine ⟨E × Fin L,inferInstance,inferInstance,inferInstance,b,?_,hb0,hb1,hbt,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact (show N ≤ L by omega).trans (Nat.le_mul_of_pos_left _ hE)
  intro t r hr ht hd
  obtain _|d := r
  · omega
  obtain ⟨ht',hd'⟩ := order_budget hB ht hd
  obtain ⟨μ,F,_,hpos,hsa,hsos,hF,hprice,hbest⟩ := hall t d ht' hd'
  refine ⟨_,_,hsa,hsos,nplus_of_sa _ μ hpos hsa,?_,?_,?_⟩
  · intro U hu hv
    simp [arcMoment,hu,hv]
  · exact (hprice (t+1) (by omega)).symm ▸ hF
  · intro a l hl
    dsimp only [b]
    rw [hprice _ (by omega)]
    exact hbest a l hl

theorem balanced_of_standard {ρ : ℝ} (h : StandardGaps ρ) : BalancedGap ρ := by
  obtain ⟨K,_,hall⟩ := h
  obtain ⟨V,iV,_,nV,c,hn,h0,h1,htri,ht⟩ := hall K
  obtain ⟨y,_,hsa,_,_,_,_,hgap⟩ := ht 0 1 (by decide) (by simp) (by simpa using hn)
  have hb := (hsa.tests ∅ [] (by simp)).1
  refine ⟨V,iV,nV,c,fun u v => y {(u,v)},h0,h1,htri,?_,hgap⟩
  simpa [LiteralLifting.eval, hsa.normalized] using hb

/-- The strict gap thresholds agree, even when the balanced LP point has irrational entries. -/
theorem threshold_equivalence {ρ : ℝ} (hρ : 0 ≤ ρ) : BalancedGap ρ ↔ StandardGaps ρ :=
  ⟨standard_of_balanced hρ,balanced_of_standard⟩

/-- Each nonnegative ratio below two survives the three standard lifts. -/
theorem standard_gap {ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < 2) : StandardGaps ρ :=
  standard_of_balanced hρ (balanced_gap hρ hlt)

#print axioms standard_of_balanced
#print axioms threshold_equivalence
#print axioms standard_gap

end DirectedGap
