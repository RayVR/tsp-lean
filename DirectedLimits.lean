import UniformLayers
import DirectedNPlus
import BalancedGap
import CloneOrder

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
def JointGap {V : Type} [Fintype V] [DecidableEq V] (ρ : ℝ) (K : ℕ) (c : V → V → ℝ) : Prop :=
  ∀ t r : ℕ, 1 ≤ r → K*t ≤ Fintype.card V → K*r^2 ≤ Fintype.card V →
    ∃ y z : Finset (V × V) → ℝ,
      DirectedSA t y ∧ DirectedSOS r z ∧ NPlus t 1 (fun u v => y {(u,v)}) ∧
      (∀ U, U.card ≤ t+1 → U.card ≤ 2*r → y U = z U) ∧
      0 < (∑ u, ∑ v, c u v * y {(u,v)}) ∧
      ∀ a l, IsTour a l → ρ * (∑ u, ∑ v, c u v * y {(u,v)}) < pathCost c a l a

/-- The constants in the level bounds are independent of the number of cities. -/
def StandardGaps (ρ : ℝ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (c : V → V → ℝ),
      N ≤ Fintype.card V ∧
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
      (∀ u v w, c u w ≤ c u v + c v w) ∧ JointGap ρ K c

/-- On one family, the sum-of-squares order has matching upper and lower exponents.
Each factor above one has a uniform upper bound on its required order. -/
def SharpFamily (ρ : ℝ) : Prop :=
  ∃ (K : ℕ) (J : ℝ → ℕ), 1 ≤ K ∧ ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (c : V → V → ℝ),
      N ≤ Fintype.card V ∧
      (∀ u, c u u = 0) ∧ (∀ u v, u ≠ v → 1 ≤ c u v) ∧
      (∀ u v w, c u w ≤ c u v + c v w) ∧ JointGap ρ K c ∧
      ∃ u z, IsTour u z ∧ (∀ a l, IsTour a l → pathCost c u z u ≤ pathCost c a l a) ∧
        ∀ τ : ℝ, 1 < τ → ∀ r : ℕ, J τ * Fintype.card V ≤ r^2 →
          ∀ y, DirectedSOS r y → pathCost c u z u ≤ τ * ∑ i, ∑ j, c i j * y {(i,j)}

theorem sharp_of_balanced {ρ : ℝ} (hρ : 0 ≤ ρ) (h : BalancedGap ρ) : SharpFamily ρ := by
  classical
  obtain ⟨V,iV,nV,c,x,h0,h1,htri,hx,hgap⟩ := h
  let J := fun τ : ℝ => if ht : 1 < τ then (clone_order c h0 h1 htri ht).choose else 0
  obtain ⟨E,iE,dE,nE,s,B,A,σ,π,hs,hB,hA,hfam⟩ := copy_family hρ c h0 h1 htri x hx hgap
  have hE : 0 < Fintype.card E := Fintype.card_pos
  refine ⟨Fintype.card E * B, J, Nat.mul_pos hE (by omega),?_⟩
  intro N
  let L := N+3
  letI : NeZero L := ⟨by dsimp [L]; omega⟩
  letI : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.mpr (by dsimp [L]; omega)
  let b := DirectedProjection.cost (fun u : E × Fin L => s u.1) c
    ((A:ℝ) * Fintype.card (E × Fin L))
  obtain ⟨hb0,hb1,hbt,hall⟩ := hfam L (by omega)
  refine ⟨E × Fin L,inferInstance,inferInstance,inferInstance,b,?_,hb0,hb1,hbt,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact (show N ≤ L by omega).trans (Nat.le_mul_of_pos_left _ hE)
  case refine_3 =>
    obtain ⟨u,z,hu,hmin⟩ := tour_minimum b
    refine ⟨u,z,hu,hmin,?_⟩
    intro τ ht r hr y hy
    have hp : Function.Surjective (fun u : E × Fin L => s u.1) := by
      intro v
      obtain ⟨e,he⟩ := hs v
      exact ⟨(e,0),he⟩
    have ha : 0 < (A:ℝ) := by exact_mod_cast hA
    have hn : 0 < (Fintype.card (E × Fin L) : ℝ) := by positivity
    obtain ⟨v,w,hv,_,hh⟩ := (clone_order c h0 h1 htri ht).choose_spec.2
      _ _ hp _ (mul_pos ha hn)
    simp only [J,dif_pos ht] at hr
    exact (hmin v w hv).trans (hh r hr y hy)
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

theorem standard_of_balanced {ρ : ℝ} (hρ : 0 ≤ ρ) (h : BalancedGap ρ) : StandardGaps ρ := by
  obtain ⟨K,_,hK,hfam⟩ := sharp_of_balanced hρ h
  refine ⟨K,hK,fun N => ?_⟩
  obtain ⟨V,iV,dV,nV,c,hn,h0,h1,htri,hg,_⟩ := hfam N
  exact ⟨V,iV,dV,nV,c,hn,h0,h1,htri,hg⟩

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

/-- Linear Sherali–Adams and N+ levels keep the gap.
On the same metrics, the sum-of-squares order for a fixed factor has a square root bound. -/
theorem sharp_gap {ρ : ℝ} (hρ : 1 < ρ) (hlt : ρ < 2) : SharpFamily ρ :=
  sharp_of_balanced (by linarith) (balanced_gap (by linarith) hlt)

#print axioms sharp_of_balanced
#print axioms sharp_gap
#print axioms standard_of_balanced
#print axioms threshold_equivalence
#print axioms standard_gap

end DirectedGap
