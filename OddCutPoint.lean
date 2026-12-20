import MatchingLabels

/-!
# Odd cut points on regular multigraphs

A `k`-regular loopless multigraph gives a point in `OddMatching.Point` if each
odd cut has a minimum of `k` edges. For odd `k`, a lower bound of `k - 1` on
each nonconstant cut gives this odd cut bound by parity.
-/

namespace CyclePorts

open Finset FractionalCuts RailBridge

theorem boundary_add_two_mul_internal {V E : Type} {k : ℕ}
    [Fintype V] [Fintype E]
    (d : E → V × V)
    (hreg : ∀ F : V → ℕ, (∑ e, (F (d e).1 + F (d e).2)) = k * ∑ v, F v)
    (f : V → Bool) :
    boundary d f + 2 * ∑ e, (if f (d e).1 = true ∧ f (d e).2 = true then 1 else 0) =
      k * (univ.filter fun v => f v = true).card := by
  let F : V → ℕ := fun v => if f v = true then 1 else 0
  have hcard : (∑ v, F v) = (univ.filter fun v => f v = true).card :=
    (card_filter (fun v => f v = true) univ).symm
  have hsum := hreg F
  rw [hcard] at hsum
  rw [← hsum, boundary, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  dsimp only [F]
  cases f (d e).1 <;> cases f (d e).2 <;> simp [jump]

/-- A `k`-regular loopless multigraph gives a point in `OddMatching.Point`
if each odd cut has a minimum of `k` edges. -/
theorem odd_cut_point {V E : Type} {k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
    (d : E → V × V) (hk : 0 < k)
    (hloop : ∀ e, (d e).1 ≠ (d e).2)
    (hreg : ∀ F : V → ℕ, (∑ e, (F (d e).1 + F (d e).2)) = k * ∑ v, F v)
    (hodd : ∀ f : V → Bool,
      Odd (univ.filter fun v => f v = true).card → k ≤ boundary d f) :
    OddMatching.Point (graphPoint k d) := by
  refine ⟨graphPoint_symm k d, graphPoint_diag k d hloop,
    graphPoint_nonneg k d, ?_, ?_⟩
  · intro v
    have hrow : ∑ w, graphPoint k d v w = cutWeight (graphPoint k d) {v} := by
      rw [← add_sum_erase univ (fun w => graphPoint k d v w) (mem_univ v),
        graphPoint_diag k d hloop v, zero_add]
      simp only [cutWeight, crossWeight, sum_singleton]
      refine sum_congr ?_ fun _ _ => rfl
      ext w
      simp [eq_comm]
    rw [hrow, graphPoint_cut]
    have hb := boundary_add_two_mul_internal d hreg (fun i => decide (i ∈ ({v} : Finset V)))
    have hzero :
        (∑ e, if decide ((d e).1 ∈ ({v} : Finset V)) = true ∧
            decide ((d e).2 ∈ ({v} : Finset V)) = true then 1 else 0) = 0 := by
      refine sum_eq_zero fun e _ => ?_
      simp only [mem_singleton, decide_eq_true_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_and]
      intro h1 h2
      exact hloop e (h1.trans h2.symm)
    have hfilt : (univ.filter fun i => decide (i ∈ ({v} : Finset V)) = true) = {v} := by
      ext i
      simp
    rw [hzero, hfilt, card_singleton, mul_zero, add_zero, mul_one] at hb
    rw [hb]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk0]
  · intro S hS
    rw [graphPoint_cut]
    have hfilt : (univ.filter fun v => decide (v ∈ S) = true) = S := by
      ext v
      simp
    have hb : k ≤ boundary d (fun v => decide (v ∈ S)) :=
      hodd (fun v => decide (v ∈ S)) (by rwa [hfilt])
    have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
    have hbreal : (k : ℝ) ≤ (boundary d (fun v => decide (v ∈ S)) : ℝ) := by
      exact_mod_cast hb
    calc
      (2 : ℝ) = (2 / (k : ℝ)) * (k : ℝ) := by field_simp
      _ ≤ (2 / (k : ℝ)) * (boundary d (fun v => decide (v ∈ S)) : ℝ) := by gcongr

theorem odd_nonconstant {V : Type} [Fintype V] (he : Even (Fintype.card V))
    (f : V → Bool) (hf : Odd (univ.filter fun v => f v = true).card) :
    PathSubtour.Nonconstant f := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hf.pos
  have hnotall : ¬ ∀ v : V, f v = true := by
    intro hall
    have hfull : (univ.filter fun v => f v = true) = univ :=
      filter_true_of_mem fun v _ => hall v
    rw [hfull, card_univ] at hf
    exact (Nat.not_even_iff_odd.mpr hf) he
  obtain ⟨v, hv⟩ := not_forall.mp hnotall
  refine ⟨u, v, ?_⟩
  rw [(mem_filter.mp hu).2]
  exact Ne.symm hv

/-- For odd `k` on a `k`-regular multigraph, a lower bound of `k - 1` on each
nonconstant cut gives `k` on each odd cut. -/
theorem odd_width {V E : Type} {k : ℕ} [Fintype V] [Fintype E]
    (d : E → V × V) (hk : Odd k) (he : Even (Fintype.card V))
    (hreg : ∀ F : V → ℕ, (∑ e, (F (d e).1 + F (d e).2)) = k * ∑ v, F v)
    (hcut : ∀ f : V → Bool, PathSubtour.Nonconstant f → k - 1 ≤ boundary d f) :
    ∀ f : V → Bool, Odd (univ.filter fun v => f v = true).card → k ≤ boundary d f := by
  intro f hf
  have hnc := odd_nonconstant he f hf
  have hlb : k - 1 ≤ boundary d f := hcut f hnc
  have hid := boundary_add_two_mul_internal d hreg f
  obtain ⟨t, ht⟩ := hk.mul hf
  obtain ⟨m, hm⟩ := hk
  omega

#print axioms odd_cut_point
#print axioms odd_width

end CyclePorts
