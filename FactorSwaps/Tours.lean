import FactorSwaps.TenWeights
import OddRings.Family

/-!
# A strict margin at girth ten

The graph has degree four, a proper edge coloring with four colors
and the small cut bounds through width eight. Cuts of size ten
may cross or have repeated endpoints.
-/

namespace RailBridge.FactorSwap
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {n : ℕ} {X Y : Finset E} {A B : Finset V} {v : V}

open CycleMixture FractionalCuts TSPRealTours
open scoped Classical

omit [Fintype V] [DecidableEq E] in
theorem Girth.loopless (hG : Girth g n) (hn : 2 ≤ n) (e : E) : (g e).1 ≠ (g e).2 := by
  intro h
  have hs := hG {(g e).1} (singleton_nonempty _) (by rw [card_singleton]; omega)
  have hm : e ∈ inside g {(g e).1} := by simp [h]
  rw [card_singleton] at hs
  have := card_pos.mpr (show (inside g {(g e).1}).Nonempty from ⟨e,hm⟩)
  omega

omit [DecidableEq E] in
theorem short_sides (hw : Ten.CutBound g) : ShortSides g (135/17) := by
  intro S s
  let f (v : V) := decide (v ∈ S)
  have hl (k : ℕ) (h1 : 1 ≤ k) (h4 : k ≤ 4) (hc : (border g S).card < 2*k+2) :
      s ≤ (k:ℝ) - 1 := by
    have hn : min S.card (univ \ S).card < k := by
      by_contra! h
      rw [card_border_boundary] at hc
      refine (not_le.mpr hc) (hw f k h1 h4 ?_)
      rintro (_|_)
      · have he : Ten.side f false = univ \ S := by ext; simp [Ten.side,f]
        rw [he]
        exact (le_min_iff.mp h).2
      · have he : Ten.side f true = S := by ext; simp [Ten.side,f]
        rw [he]
        exact (le_min_iff.mp h).1
    have h : s+1 ≤ (k:ℝ) := by dsimp [s]; exact_mod_cast hn
    linarith
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := hl 2 (by decide) (by decide) (by omega)
    norm_num at this
    exact this
  · have := hl 3 (by decide) (by decide) (by omega)
    norm_num at this
    linarith
  · have := hl 4 (by decide) (by decide) (by omega)
    norm_num at this
    linarith

variable [Nontrivial V]

/-- Select the coloring uniformly before the choice of costs. -/
theorem proper_tours (r : V) (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 10) (hs : ShortSides g (135/17)) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (4253/3190) * objective c (graphPoint 4 g) := by
  letI : Nonempty (Coloring g) := ⟨⟨hc.choose,hc.choose_spec⟩⟩
  have hl := hG.loopless (by decide)
  let p (_ : Coloring g) := (Fintype.card (Coloring g) : ℝ)⁻¹
  have ht : ∑ k, p k = 1 := by
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact mul_inv_cancel₀ (by positivity)
  have hx (k : Coloring g) := first_two hl k.property
  have hy (k : Coloring g) := (hx k).other hg hl
  have hs' : ShortSides g (3 * (180/17) / 4) := by
    rw [show (3 * (180/17) / 4 : ℝ) = 135/17 by norm_num]
    exact hs
  have h := even_factor_tours r hg hl hs' (L := 180/17) (by norm_num)
    (p := p) (F := fun k => firstPair k.val)
    (u := fun k => weight g (firstPair k.val)) (w := fun k => weight g (univ \ firstPair k.val))
    (fun _ => by unfold p; positivity) ht hx hy
    (fun k => first_even k.property) (fun k => other_even k.property)
    (fun k => hG.cover (hx k) (first_even k.property))
    (fun k => hG.cover (hy k) (other_even k.property))
    (fun _ => weight_lower _ _) (fun _ => weight_lower _ _)
    (fun v => (hG.mean_weight hl v).trans (by norm_num))
  rw [show (55*(180/17)-82)/(43*(180/17)-80) = (4253/3190:ℝ) by norm_num] at h
  exact h

/-- In the bipartite case the graph supplies the coloring. -/
theorem bipartite_tours (r : V) (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hG : Girth g 10) (hw : Ten.CutBound g) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (4253/3190) * objective c (graphPoint 4 g) := by
  exact proper_tours r hg (OddRing.exists_proper hz hg.degree) hG (short_sides hw)

#print axioms proper_tours
#print axioms bipartite_tours

end
end RailBridge.FactorSwap
