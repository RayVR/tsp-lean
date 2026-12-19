import FundamentalFeasible

/-!
# Cut bound for a split fiber

A matching table with variable weights gives a cut weight of two or more
for each cut that divides a fiber. Two mixed fibers each supply one unit
from the internal matchings. With one mixed fiber, the external matching
increases the total cut weight to two or more when `H` and `L` commute.
-/

namespace FundamentalMatch

open Finset FractionalCuts CutObjectives
open scoped BigOperators

noncomputable section

theorem var_table_symm {W : Type} [DecidableEq W]
    {M H L : W → W} (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    {a : W → ℝ} (haH : ∀ p, a (H p) = a p) (haL : ∀ p, a (L p) = a p)
    (p q : W) :
    table M H L (a p) p q = table M H L (a q) q p := by
  rw [table_symm hM.1 hH.1 hL.1]
  by_cases h : p = H q
  · subst p
    rw [haH]
  by_cases l : p = L q
  · subst p
    rw [haL]
  simp [table,h,l]

private theorem cutWeight_var_table {W : Type} [Fintype W] [DecidableEq W]
    {M H L : W → W} (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    {a : W → ℝ} (haH : ∀ p, a (H p) = a p) (haL : ∀ p, a (L p) = a p)
    (S : Finset W) :
    cutWeight (fun p q => table M H L (a p) p q) S =
      (∑ p, (delta S p (M p) + (1 - a p) * delta S p (H p)) / 2) +
        (∑ p, a p * delta S p (L p) / 2) := by
  rw [← objective_delta (var_table_symm hM hH hL haH haL)]
  unfold objective table
  have hrow (p : W) :
      ∑ q, delta S p q *
          ((if q = M p then (1 : ℝ) else 0) +
            (if q = H p then 1 - a p else 0) + if q = L p then a p else 0) =
        delta S p (M p) + (1 - a p) * delta S p (H p) + a p * delta S p (L p) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (M p),
      Finset.sum_ite_eq' Finset.univ (H p),
      Finset.sum_ite_eq' Finset.univ (L p)]
    simp
    ring
  simp_rw [hrow]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private theorem fiber_delta_eq_card {W F : Type} [Fintype W] [DecidableEq W] [DecidableEq F]
    (pi : W → F) (M : W → W) (S : Finset W) (v : F) :
    (∑ p ∈ univ.filter (fun p => pi p = v), delta S p (M p)) =
      (fiberMismatches pi M S v).card := by
  unfold fiberMismatches
  rw [← Finset.sum_boole (fun p => pi p = v ∧ decide (p ∈ S) ≠ decide (M p ∈ S)) univ,
    sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : pi p = v <;> simp [delta, hp]

private theorem mixed_internal_one {W F : Type} [Fintype W] [DecidableEq W] [DecidableEq F]
    {pi : W → F} {M H : W → W}
    (hM : IsMatching M) (hH : IsMatching H)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    {a : W → ℝ} (hu : ∀ p, a p ≤ 1 / 2)
    (S : Finset W) {v : F} (hv : mixed pi S v) :
    1 ≤ ∑ p ∈ univ.filter (fun p => pi p = v),
      (delta S p (M p) + (1 - a p) * delta S p (H p)) / 2 := by
  have hfour := mixed_mismatch_four hM hH hMi hHi hc S hv
  have hMsum := fiber_delta_eq_card pi M S v
  have hHsum := fiber_delta_eq_card pi H S v
  have hfourR : (4 : ℝ) ≤
      (∑ p ∈ univ.filter (fun p => pi p = v), delta S p (M p)) +
        ∑ p ∈ univ.filter (fun p => pi p = v), delta S p (H p) := by
    rw [hMsum, hHsum]
    exact_mod_cast hfour
  have hpoint (p : W) (_ : p ∈ univ.filter (fun p => pi p = v)) :
      (delta S p (M p) + delta S p (H p)) / 4 ≤
        (delta S p (M p) + (1 - a p) * delta S p (H p)) / 2 := by
    have hdm := delta_nonneg S p (M p)
    have hdh := delta_nonneg S p (H p)
    have hap := hu p
    nlinarith
  have hsum := sum_le_sum hpoint
  rw [← sum_div, sum_add_distrib] at hsum
  linarith

private theorem external_one_fiber_var {W F : Type} [Fintype W] [DecidableEq W] [DecidableEq F]
    {pi : W → F} {L : W → W} (hL : IsMatching L) (he : ∀ p, pi (L p) ≠ pi p)
    {a : W → ℝ} (ha : ∀ p, 0 ≤ a p) (haL : ∀ p, a (L p) = a p)
    (S : Finset W) (v : F) :
    (∑ p ∈ univ.filter (fun p => pi p = v), a p * delta S p (L p)) ≤
      ∑ p, a p * delta S p (L p) / 2 := by
  let g : W → ℝ := fun p => if pi p = v then a p * delta S p (L p) else 0
  have hle (p : W) : g p + g (L p) ≤ a p * delta S p (L p) := by
    have hsym : a (L p) * delta S (L p) (L (L p)) = a p * delta S p (L p) := by
      rw [haL p, hL.1 p, delta_symm]
    by_cases hp : pi p = v
    · simp [g, hp, show pi (L p) ≠ v from hp ▸ he p]
    by_cases hp' : pi (L p) = v
    · simp [g, hp, hp', hsym]
    simpa [g, hp, hp'] using mul_nonneg (ha p) (delta_nonneg S p (L p))
  have hsum := sum_le_sum (s := univ) (fun p _ => hle p)
  have hperm : ∑ p, g (L p) = ∑ p, g p :=
    Fintype.sum_equiv (hL.1.toPerm _) _ _ fun _ => rfl
  rw [sum_add_distrib, hperm, ← two_mul] at hsum
  rw [sum_filter, ← sum_div]
  change ∑ p, g p ≤ (∑ p, a p * delta S p (L p)) / 2
  linarith

/-- Each cut that divides a fiber has a cut weight of two or more in the variable-weight table. -/
theorem split_fiber_bound {W F : Type} [Fintype W] [DecidableEq W] {pi : W → F} {M H L : W → W}
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (a : W → ℝ) (ha : ∀ p, 0 ≤ a p) (hu : ∀ p, a p ≤ 1 / 2)
    (haH : ∀ p, a (H p) = a p) (haL : ∀ p, a (L p) = a p)
    (S : Finset W) (hs : ∃ i j, pi i = pi j ∧ i ∈ S ∧ j ∉ S) :
    2 ≤ cutWeight (fun p q => table M H L (a p) p q) S := by
  classical
  obtain ⟨i, j, hij, hiS, hjS⟩ := hs
  let v : F := pi i
  have hv : mixed pi S v := ⟨i, j, rfl, hij.symm, hiS, hjS⟩
  rw [cutWeight_var_table hM hH hL haH haL S]
  let f : W → ℝ := fun p => (delta S p (M p) + (1 - a p) * delta S p (H p)) / 2
  have hf_nonneg (p : W) : 0 ≤ f p := by
    dsimp only [f]
    have hdm := delta_nonneg S p (M p)
    have hdh := delta_nonneg S p (H p)
    have hap := hu p
    nlinarith
  have hext_nonneg : 0 ≤ ∑ p, a p * delta S p (L p) / 2 :=
    sum_nonneg fun p _ => div_nonneg (mul_nonneg (ha p) (delta_nonneg S p (L p))) (by norm_num)
  by_cases hsecond : ∃ w, w ≠ v ∧ mixed pi S w
  · obtain ⟨w, hwv, hw⟩ := hsecond
    have hv1 := mixed_internal_one hM hH hMi hHi hc hu S hv
    have hw1 := mixed_internal_one hM hH hMi hHi hc hu S hw
    let Av := univ.filter (fun p => pi p = v)
    let Aw := univ.filter (fun p => pi p = w)
    have hdisj : Disjoint Av Aw := by
      rw [disjoint_left]
      intro p hpv hpw
      simp only [Av, Aw, mem_filter, mem_univ, true_and] at hpv hpw
      exact hwv (hpw.symm.trans hpv)
    have hunion : (∑ p ∈ Av, f p) + (∑ p ∈ Aw, f p) ≤ ∑ p, f p := by
      rw [← sum_union hdisj]
      exact sum_le_univ_sum_of_nonneg hf_nonneg
    change 2 ≤ (∑ p, f p) + ∑ p, a p * delta S p (L p) / 2
    linarith
  · push_neg at hsecond
    let Av := univ.filter (fun p => pi p = v)
    have hterm (p : W) (hp : p ∈ Av) :
        a p * delta S p (H p) ≤
          a p * delta S p (L p) + a (H p) * delta S (H p) (L (H p)) := by
      have hpv : pi p = v := (mem_filter.mp hp).2
      have hLp_ne : pi (L p) ≠ v := fun h => he p (h.trans hpv.symm)
      have hsame_fiber : pi (L p) = pi (L (H p)) := by
        rw [← hcomm p, hHi (L p)]
      have hnotmix : ¬ mixed pi S (pi (L p)) := hsecond (pi (L p)) hLp_ne
      have hsame_mem : L p ∈ S ↔ L (H p) ∈ S :=
        ⟨fun h1 => Classical.byContradiction fun h2 =>
          hnotmix ⟨L p, L (H p), rfl, hsame_fiber.symm, h1, h2⟩,
         fun h2 => Classical.byContradiction fun h1 =>
          hnotmix ⟨L (H p), L p, hsame_fiber.symm, rfl, h2, h1⟩⟩
      have hzero : delta S (L p) (L (H p)) = 0 := by
        simp [delta, hsame_mem]
      have h1 := delta_triangle S p (L p) (H p)
      have h2 := delta_triangle S (L p) (L (H p)) (H p)
      rw [hzero, zero_add, delta_symm S (L (H p)) (H p)] at h2
      have hd : delta S p (H p) ≤ delta S p (L p) + delta S (H p) (L (H p)) := by linarith
      calc a p * delta S p (H p)
          ≤ a p * (delta S p (L p) + delta S (H p) (L (H p))) :=
            mul_le_mul_of_nonneg_left hd (ha p)
        _ = a p * delta S p (L p) + a (H p) * delta S (H p) (L (H p)) := by
            rw [mul_add, haH p]
    have hreindex :
        (∑ p ∈ Av, a (H p) * delta S (H p) (L (H p))) =
          ∑ p ∈ Av, a p * delta S p (L p) := by
      refine Finset.sum_bij (fun p _ => H p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Av, mem_filter, mem_univ, true_and] at hp ⊢
        exact (hHi p).trans hp
      · intro p _ q _ heq
        exact hH.1.injective heq
      · intro q hq
        refine ⟨H q, ?_, hH.1 q⟩
        simp only [Av, mem_filter, mem_univ, true_and] at hq ⊢
        rw [hHi q]
        exact hq
      · intro p _
        rfl
    have hH_le_L :
        (∑ p ∈ Av, a p * delta S p (H p)) ≤
          2 * ∑ p ∈ Av, a p * delta S p (L p) := by
      have hsum := sum_le_sum hterm
      rw [sum_add_distrib, hreindex, ← two_mul] at hsum
      exact hsum
    have hext := external_one_fiber_var hL he ha haL S v
    have hin : ∑ p ∈ Av, f p ≤ ∑ p, f p := sum_le_univ_sum_of_nonneg hf_nonneg
    have hfour := mixed_mismatch_four hM hH hMi hHi hc S hv
    have hfourR : (4 : ℝ) ≤
        (∑ p ∈ Av, delta S p (M p)) + ∑ p ∈ Av, delta S p (H p) := by
      rw [fiber_delta_eq_card pi M S v, fiber_delta_eq_card pi H S v]
      exact_mod_cast hfour
    have hcombine :
        (∑ p ∈ Av, f p) + (∑ p ∈ Av, a p * delta S p (H p)) / 2 =
          ((∑ p ∈ Av, delta S p (M p)) + ∑ p ∈ Av, delta S p (H p)) / 2 := by
      dsimp only [f]
      rw [← sum_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      ring
    change 2 ≤ (∑ p, f p) + ∑ p, a p * delta S p (L p) / 2
    linarith

#print axioms split_fiber_bound

end

end FundamentalMatch
