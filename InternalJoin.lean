import MetricOddJoin

/-!
# Metric tours with internal parity correction

A vector `z` with zero weight between fibers of `pi` gives an internal parity correction.
If each internal parity correction connects the multigraph, a tour has cost equal to or less than the bound.
-/

namespace FractionalCuts

open Finset TSPRealTours RailBridge

/-- If internal parity corrections connect the multigraph, a tour has cost equal to or less than the bound. -/
theorem odd_cut_internal {W F E : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    [Fintype E] (d : E → W × W) (pi : W → F)
    (z : W → W → ℝ) (hs : ∀ i j, z i j = z j i) (hd : ∀ i, z i i = 0)
    (hp : ∀ i j, 0 ≤ z i j)
    (hi : ∀ i j, pi i ≠ pi j → z i j = 0)
    (hcut : ∀ g : W → Bool, Odd (univ.filter fun e => g (d e).1 ≠ g (d e).2).card →
      2 ≤ cutWeight z (univ.filter fun v => g v))
    (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t)
    (hconn : ∀ {J : Type} [Fintype J] (b : J → W × W),
      (∀ j, pi (b j).1 = pi (b j).2) →
      (∀ f : W → ZMod 2, (∑ e, (f (Sum.elim d b e).1 + f (Sum.elim d b e).2)) = 0) →
      ∀ g : W → Bool, (∀ e, g (Sum.elim d b e).1 = g (Sum.elim d b e).2) → ∀ i j, g i = g j) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (∑ e, c (d e).1 (d e).2) + objective c z / 2 := by
  classical
  obtain ⟨S, _, hS, hodd⟩ := odd_endpoint_set d
  have hmin (U : Finset W) (hu : Odd (U ∩ S).card) : 2 ≤ cutWeight z U := by
    have h := hcut (fun v => decide (v ∈ U)) ((hodd U).mp hu)
    simpa using h
  obtain ⟨I, _, p, J, hJ, a, hp', h1, _, hpar, hprice⟩ := terminal_join S z hs hd hp hmin
  let c' : W → W → ℝ := fun u v => if pi u = pi v then c u v else |objective c z / 2| + 1
  have hcn (u v : W) : 0 ≤ c u v := by linarith [cz u, ct u v u, cs v u]
  have hc's (u v : W) : c' u v = c' v u := by
    dsimp [c']
    by_cases h : pi u = pi v
    · rw [if_pos h, if_pos h.symm, cs u v]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hc'z (u : W) : c' u u = 0 := by simp [c', cz u]
  have hc'n (u v : W) : 0 ≤ c' u v := by
    dsimp [c']
    split_ifs
    · exact hcn u v
    · linarith [abs_nonneg (objective c z / 2)]
  have hobj : objective c' z = objective c z := by
    unfold objective
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : pi u = pi v
    · simp [c', h]
    · simp [hi u v h]
  obtain ⟨i, hi'⟩ := AverageRepair.exists_le_weighted_average
    (f := fun i => ∑ e, c' (a i e).1 (a i e).2) hp' h1
  rw [hprice c' hc's hc'z, hobj] at hi'
  letI : Fintype (J i) := hJ i
  have hint (j : J i) : pi (a i j).1 = pi (a i j).2 := by
    by_cases h : pi (a i j).1 = pi (a i j).2
    · exact h
    · exfalso
      have hle : c' (a i j).1 (a i j).2 ≤ objective c z / 2 :=
        (single_le_sum (fun e _ => hc'n (a i e).1 (a i e).2) (mem_univ j)).trans hi'
      dsimp [c'] at hle
      rw [if_neg h] at hle
      linarith [le_abs_self (objective c z / 2)]
  have hcost : (∑ e, c (a i e).1 (a i e).2) ≤ objective c z / 2 := by
    refine le_trans (le_of_eq ?_) hi'
    exact sum_congr rfl fun e _ => by simp [c', hint e]
  let ends : E ⊕ J i → W × W := Sum.elim d (a i)
  have heven (f : W → ZMod 2) : (∑ e, (f (ends e).1 + f (ends e).2)) = 0 := by
    simp only [Fintype.sum_sum_type, ends, Sum.elim_inl, Sum.elim_inr, hpar, hS]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  obtain ⟨l, hl, hm⟩ := parity_tour r ends heven (hconn (a i) hint heven)
  refine ⟨l, hl, (hm c cs cz ct).trans ?_⟩
  simp only [Fintype.sum_sum_type, ends, Sum.elim_inl, Sum.elim_inr]
  linarith

#print axioms odd_cut_internal

end FractionalCuts
