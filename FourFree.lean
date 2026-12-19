import ArmOrder
import PortSplitWeight
import PortHalfRound
import FourFeasible
import FourInterpolate
import FourChainLabels

/-!
# Four thirds on four tight chains

A subtour point `x` on `Σ i : Fin 4, W i` has tight suffix cuts on each arm `W i`.
Real weights are permitted. No pair of blocks must have a tight union.

Each vertex divides into two ports on `(Σ i : Fin 4, W i) × Bool` by `exists_port_split`.
`half_of_port_split` gives a half-integral candidate `y` with the same tight suffix cuts and an
objective value not more than `FractionalCuts.objective c x`.
`four_affine_interpolate_of_half_integral` and `four_leg_subtourFeasible` give a subtour point `z`
with one tight pair cut.
The point `z` has the same tight suffix cuts and an objective value not more than
`FractionalCuts.objective c x`.
`four_chains_tight_pair_lower` then gives a metric tour at each root `r`.
-/

namespace TightChain

open Finset
open scoped BigOperators

noncomputable section

/-- Give a subtour point `z` with one tight pair cut from a subtour point `x` on four tight arms.
The point `z` keeps all tight suffix cuts and has an objective value not more than
`FractionalCuts.objective c x`. -/
theorem exists_tight_pair_feasible
    {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x c : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (hc : ∀ u v, c u v = c v u) :
    ∃ z : (Σ i, W i) → (Σ i, W i) → ℝ,
      FractionalCuts.SubtourFeasible z ∧
      (∀ i (w : W i), FractionalCuts.cutWeight z
        ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2) ∧
      (∃ i j : Fin 4, i ≠ j ∧ FractionalCuts.cutWeight z (block i ∪ block j) = 2) ∧
      FractionalCuts.objective c z ≤ FractionalCuts.objective c x := by
  have hout :
      ∀ u : Σ i, W i, (∃ v, armUp u v) → (∑ v, if armUp u v then x u v else 0) = 1 :=
    armUp_hout_of_tight_suffixes hx ht
  obtain ⟨b, hbsym, hbnn, hbrow, hbproj, hbup⟩ :=
    exists_port_split x armUp hx.symm hx.nonneg hx.row_sum hout
  obtain ⟨y, hysym, hydiag, hynn, hyrow, hyout, hyhalf, _, hycost⟩ :=
    half_of_port_split hx.diag_zero hc hbsym hbnn hbrow hbproj hbup
  have hty : ∀ i (w : W i), FractionalCuts.cutWeight y
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2 :=
    tight_suffixes_of_armUp_hout hysym hydiag hyrow hyout
  have hbm_half : ∀ j : Fin 4, j ≠ 0 → ∃ k : ℕ, 2 * bundleMass y 0 j = (k : ℝ) :=
    fun j _ => bundleMass_half_integral hyhalf 0 j
  obtain ⟨z, hzsym, hznn, hzdiag, hzrow, htz, hzcost, hpair⟩ :=
    four_affine_interpolate_of_half_integral hx ht hysym hynn hydiag hyrow hty hycost hbm_half
  have hz : FractionalCuts.SubtourFeasible z :=
    four_leg_subtourFeasible hzsym hzdiag hznn hzrow htz hpair
  exact ⟨z, hz, htz, hpair, hzcost⟩

/-- Give a metric tour on four tight chains.
If each distance between different vertices is not less than `δ`, the cost is not more than
`4 / 3` of the objective minus `2 / 3 * δ`. -/
theorem four_chains_free_lower {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ k, W k) {c : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    {δ : ℝ} (hδ : ∀ u v, u ≠ v → δ ≤ c u v) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x - (2 / 3 : ℝ) * δ := by
  obtain ⟨z, hz, htz, hpair, hzcost⟩ := exists_tight_pair_feasible hx ht hc
  obtain ⟨l, hl, hcost⟩ := four_chains_tight_pair_lower hz htz hpair r hc h0 htri hδ
  exact ⟨l, hl, by linarith⟩

/-- Give a metric tour on four tight chains.
The tour cost is not more than `4 / 3` of the Held-Karp LP objective. -/
theorem four_chains_free {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ k, W k) {c : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  obtain ⟨l, hl, hcost⟩ :=
    four_chains_free_lower hx ht r hc h0 htri (δ := 0) fun u v _ => by
      have h := htri u v u
      rw [h0 u, hc v u] at h
      linarith
  exact ⟨l, hl, by linarith⟩

/-- Give a strict `4 / 3` tour limit on four tight chains.
Different vertices have positive distance. -/
theorem four_chains_free_strict {W : Fin 4 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ k, W k) {c : (Σ k, W k) → (Σ k, W k) → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hpos : ∀ u v, u ≠ v → 0 < c u v) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r <
        (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  let P : Finset ((Σ k, W k) × (Σ k, W k)) :=
    Finset.univ.filter fun q => q.1 ≠ q.2
  have h01 : (⟨(0 : Fin 4), (⊤ : W 0)⟩ : Σ k, W k) ≠ ⟨(1 : Fin 4), (⊤ : W 1)⟩ := by
    intro h
    have hfst : (0 : Fin 4) = 1 := congrArg Sigma.fst h
    exact (by decide : (0 : Fin 4) ≠ 1) hfst
  have hP : P.Nonempty :=
    ⟨(⟨0, ⊤⟩, ⟨1, ⊤⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩⟩
  obtain ⟨q₀, hq₀P, hq₀min⟩ := Finset.exists_min_image P (fun q => c q.1 q.2) hP
  have hq₀ne : q₀.1 ≠ q₀.2 := (Finset.mem_filter.mp hq₀P).2
  have hδ_pos : 0 < c q₀.1 q₀.2 := hpos q₀.1 q₀.2 hq₀ne
  have hδ : ∀ u v : Σ k, W k, u ≠ v → c q₀.1 q₀.2 ≤ c u v := fun u v huv =>
    hq₀min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  obtain ⟨l, hl, hcost⟩ := four_chains_free_lower hx ht r hc h0 htri hδ
  exact ⟨l, hl, by linarith⟩

#print axioms exists_tight_pair_feasible
#print axioms four_chains_free_lower
#print axioms four_chains_free
#print axioms four_chains_free_strict

end

end TightChain
