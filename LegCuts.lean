import TwinCuts

/-!
# Cut equations on a tight leg

A subtour point has tight suffix cuts along an injective leg.
Each pair of successive suffixes has equal cut weights.
The vertex that separates these suffixes has degree two.
Thus one unit goes to higher vertices.
The other unit goes to lower vertices or to other blocks.
-/

namespace TightChain

open Finset FractionalCuts
open scoped BigOperators

/-- A subtour point has tight suffix cuts along an injective leg.
Each non-top vertex sends total weight one to higher vertices on the leg. -/
theorem leg_outgoing {W V : Type} [Fintype W] [LinearOrder W] [OrderTop W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, FractionalCuts.cutWeight x ((Finset.univ.filter fun t => w ≤ t).image p) = 2) :
    ∀ u : W, u ≠ ⊤ → (∑ v, if u < v then x (p u) (p v) else 0) = 1 := by
  intro u hu
  let S : Finset V := (Finset.univ.filter fun t => u ≤ t).image p
  have hpu : p u ∈ S := mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, le_rfl⟩, rfl⟩
  have hgt_ne : (Finset.univ.filter fun t => u < t).Nonempty :=
    ⟨⊤, mem_filter.mpr ⟨mem_univ ⊤, lt_top_iff_ne_top.mpr hu⟩⟩
  let next : W := (Finset.univ.filter fun t => u < t).min' hgt_ne
  have hnext_gt : u < next := (mem_filter.mp (min'_mem _ hgt_ne)).2
  have herase : S.erase (p u) = (Finset.univ.filter fun t => next ≤ t).image p := by
    ext v
    simp only [S, mem_erase, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hne, t, hut, rfl⟩
      have hlt : u < t := lt_of_le_of_ne hut fun h => hne (congrArg p h.symm)
      exact ⟨t, min'_le _ t (mem_filter.mpr ⟨mem_univ t, hlt⟩), rfl⟩
    · rintro ⟨t, hnt, rfl⟩
      have hlt : u < t := lt_of_lt_of_le hnext_gt hnt
      exact ⟨fun h => (ne_of_gt hlt) (hp h), t, le_of_lt hlt, rfl⟩
  have hcut_diff := cutWeight_erase hx.symm hx.diag_zero hpu
  rw [herase, ht next, ht u] at hcut_diff
  have hrow := sum_add_sum_compl S (x (p u))
  rw [hx.row_sum (p u)] at hrow
  have hsumS : ∑ w ∈ S, x (p u) w = 1 := by linarith
  rw [← hsumS, sum_image (fun a _ b _ h => hp h), sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [hlt, le_of_lt hlt]
  · simp [hx.diag_zero]
  · simp [not_le_of_gt hgt, not_lt_of_gt hgt]

/-- A subtour point has tight suffix cuts along an injective leg.
The sum of external weight and lower-leg weight equals two at `⊤` and one at each other vertex. -/
theorem leg_incoming {W V : Type} [Fintype W] [LinearOrder W] [OrderTop W] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : FractionalCuts.SubtourFeasible x) (p : W → V) (hp : Function.Injective p)
    (ht : ∀ w, FractionalCuts.cutWeight x ((Finset.univ.filter fun t => w ≤ t).image p) = 2)
    (l r : W → ℝ) (hext : ∀ v, l v + r v + (∑ u, x (p v) (p u)) = 2) :
    ∀ v : W, l v + r v + (∑ u, if u < v then x (p u) (p v) else 0) = if v = ⊤ then 2 else 1 := by
  intro v
  have hsplit :
      (∑ u : W, x (p v) (p u)) =
        (∑ u : W, if u < v then x (p u) (p v) else 0) +
          (∑ u : W, if v < u then x (p v) (p u) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt, hx.symm (p u) (p v)]
    · simp [hx.diag_zero]
    · simp [hgt, not_lt_of_gt hgt]
  have hdeg := hext v
  rw [hsplit] at hdeg
  by_cases hv : v = ⊤
  · subst hv
    have hzero : (∑ u : W, if (⊤ : W) < u then x (p ⊤) (p u) else 0) = 0 := by
      simp
    simp only [↓reduceIte]
    linarith
  · have hout := leg_outgoing hx p hp ht v hv
    simp only [hv, ↓reduceIte]
    linarith

#print axioms leg_outgoing
#print axioms leg_incoming

end TightChain
