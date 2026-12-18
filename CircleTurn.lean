import FundamentalTable
import MetricDetours

/-!
# Turns with two internal matchings

Each city has a unit edge, a heavier fractional edge and a light edge.
A support turn uses the first two edges or the light edge.
The residual on the light edge limits the second choice.
-/

namespace FundamentalMatch
open Finset FractionalCuts TourHull
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M H L : W → W} {a : ℝ} {T : W → W → W → ℝ}

/-- Assign weight one third to the pair of internal edges. -/
def circleTurn (M H : W → W) (v i j : W) : ℝ :=
  if (i = M v ∧ j = H v) ∨ (i = H v ∧ j = M v) then 1/3 else 0

omit [Fintype W] in
private theorem turn_neighbors
    (h : ∀ p i j, 0 < T p i j → 0 < table M H L a p i ∧ 0 < table M H L a p j)
    {p i j} (ht : 0 < T p i j) : i = M p ∨ i = H p ∨ i = L p := by
  by_contra! hno
  have he := (h _ _ _ ht).1
  simp [table, hno.1, hno.2.1, hno.2.2] at he

/-- The total weight equals the light arm weight plus the internal turn weight. -/
theorem light_arm_identity
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hn : ∀ p i j, 0 ≤ T p i j) (hs : ∀ p i j, T p i j = T p j i)
    (hd : ∀ p i, T p i i = 0)
    (h : ∀ p i j, 0 < T p i j → 0 < table M H L a p i ∧ 0 < table M H L a p j)
    (v : W) :
    (∑ i, used T v i) = 2 * (T v (M v) (H v) + used T v (L v)) := by
  have hz (i j) (hm : i ≠ M v) (hh : i ≠ H v) (hl : i ≠ L v) : T v i j = 0 := by
    refine le_antisymm (not_lt.mp fun hp => ?_) (hn _ _ _)
    exact (turn_neighbors h hp).elim hm fun he => he.elim hh hl
  let S : Finset W := {M v,H v,L v}
  have hsum (f : W → ℝ) (hf : ∀ i, i ≠ M v → i ≠ H v → i ≠ L v → f i = 0) :
      ∑ i, f i = f (M v) + (f (H v) + f (L v)) := by
    rw [← sum_subset (subset_univ S) (f := f) (by
      intro i _ hi
      simp only [S, mem_insert, mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2.1 hi.2.2)]
    simp [S, hMH v, hML v, hHL v]
  have hu (i) : used T v i = T v i (M v) + (T v i (H v) + T v i (L v)) :=
    hsum _ (fun j hm hh hl => (hs v i j).trans (hz j i hm hh hl))
  rw [hsum (used T v) (fun i hm hh hl => sum_eq_zero fun j _ => hz i j hm hh hl),
    hu, hu (H v), hu (L v), hd, hd, hd, hs v (H v) (M v), hs v (L v) (M v),
    hs v (L v) (H v)]
  ring

/-- An external edge cannot be a support shortcut.
The two endpoints of this edge have no common support neighbor. -/
theorem no_external_shortcut {V : Type} (pi : W → V)
    (hM : ∀ p, pi (M p) = pi p) (hH : ∀ p, pi (H p) = pi p)
    (hL : ∀ p, pi (L p) ≠ pi p) (hi : Function.Involutive L)
    (hx : SubtourFeasible (table M H L a)) (hn : ∀ p i j, 0 ≤ T p i j)
    (hs : ∀ p i j, T p i j = T p j i)
    (h : ∀ p i j, 0 < T p i j → 0 < table M H L a p i ∧ 0 < table M H L a p j)
    (v : W) : joined T v (L v) = 0 := by
  have he {p i j} (ht : 0 < T p i j) : pi i = pi p ∨ i = L p := by
    rcases turn_neighbors h ht with e|e|e
    · exact .inl (e.symm ▸ hM p)
    · exact .inl (e.symm ▸ hH p)
    exact .inr e
  refine sum_eq_zero fun p _ => le_antisymm (not_lt.mp ?_) (hn _ _ _)
  intro hp
  rcases he hp with hv|hv
  · have hp' : 0 < T p (L v) v := by rwa [hs]
    rcases he hp' with hv'|hv'
    · exact hL v (hv'.trans hv.symm)
    have hg := (h _ _ _ hp).1
    rw [hi.injective hv', hx.diag_zero] at hg
    exact lt_irrefl _ hg
  have hg := (h _ _ _ hp).2
  rw [hv, hi, hx.diag_zero] at hg
  exact lt_irrefl _ hg

/-- Even without a specified pairing the internal turn has a lower bound. -/
theorem internal_turn_lower {t : ℝ}
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hx : SubtourFeasible (table M H L a))
    (hn : ∀ p i j, 0 ≤ T p i j) (hs : ∀ p i j, T p i j = T p j i)
    (hd : ∀ p i, T p i i = 0)
    (h : ∀ p i j, 0 < T p i j → 0 < table M H L a p i ∧ 0 < table M H L a p j)
    (hj : ∀ p, joined T p (L p) = 0)
    (hy : SubtourFeasible (residual (fun p q => t * table M H L a p q) T))
    (v : W) : t - 1 - t * a ≤ T v (M v) (H v) := by
  have he := light_arm_identity hMH hML hHL hn hs hd h v
  have hu := (detour_totals hx hn hd hy).2 v
  have hr := hy.nonneg v (L v)
  rw [FractionalCuts.residual, hj, table_L a hML hHL] at hr
  linarith only [he, hu, hr, used_nonneg hn (L v) v]

/-- If the light weight is below one quarter, the internal turn is the only
possible single choice at factor four thirds. -/
theorem one_turn_eq_circle (ha : a < 1/4)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hx : SubtourFeasible (table M H L a))
    (hn : ∀ p i j, 0 ≤ T p i j) (hs : ∀ p i j, T p i j = T p j i)
    (hd : ∀ p i, T p i i = 0)
    (h : ∀ p i j, 0 < T p i j → 0 < table M H L a p i ∧ 0 < table M H L a p j)
    (hj : ∀ p, joined T p (L p) = 0)
    (hy : SubtourFeasible (residual (fun p q => (4/3) * table M H L a p q) T))
    (hone : ∀ v i j u w, 0 < T v i j → 0 < T v u w →
      (u = i ∧ w = j) ∨ (u = j ∧ w = i)) :
    T = circleTurn M H := by
  funext v i j
  have hp : 0 < T v (M v) (H v) := by
    linarith only [ha, internal_turn_lower hMH hML hHL hx hn hs hd h hj hy v]
  have hz : used T v (L v) = 0 := by
    refine sum_eq_zero fun k _ => le_antisymm (not_lt.mp ?_) (hn _ _ _)
    intro hk
    exact (hone v _ _ _ _ hp hk).elim (fun e => hML v e.1.symm) (fun e => hHL v e.1.symm)
  have he : T v (M v) (H v) = 1/3 := by
    linarith only [hz, light_arm_identity hMH hML hHL hn hs hd h v,
      (detour_totals hx hn hd hy).2 v]
  unfold circleTurn
  split
  · rename_i hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    rw [hs, he]
  rename_i hpair
  exact le_antisymm (not_lt.mp fun ht => hpair (hone v _ _ _ _ hp ht)) (hn _ _ _)

#print axioms internal_turn_lower
#print axioms one_turn_eq_circle
#print axioms no_external_shortcut

end
end FundamentalMatch
