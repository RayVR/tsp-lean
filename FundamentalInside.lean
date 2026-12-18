import MatchSwitch
import FundamentalTable
import CutObjectives

/-!
# Internal cut weights

Two internal matchings connect each fiber. Each mixed fiber gives one
unit or more of cut weight. An external matching supplies the remaining weight
when all other fibers have one color.
-/

namespace FundamentalMatch

open Finset CutObjectives
open scoped BigOperators

noncomputable section

variable {W V : Type} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V]

/-- A fiber is mixed when it contains points on each shore. -/
def mixed (pi : W → V) (S : Finset W) (v : V) : Prop :=
  ∃ p q, pi p = v ∧ pi q = v ∧ p ∈ S ∧ q ∉ S

/-- The contribution of two internal matchings at one fiber. -/
def inside (pi : W → V) (M H : W → W) (a : ℝ)
    (S : Finset W) (v : V) : ℝ :=
  ∑ p ∈ univ.filter (fun p ↦ pi p = v),
    (delta S p (M p) + (1 - a) * delta S p (H p)) / 2

/-- Endpoints in one fiber with partners on the opposite shore. -/
def fiberMismatches (pi : W → V) (M : W → W)
    (S : Finset W) (v : V) : Finset W :=
  univ.filter fun p ↦ pi p = v ∧ decide (p ∈ S) ≠ decide (M p ∈ S)

omit [Fintype V] in
/-- An internal cut contribution is nonnegative. -/
theorem inside_nonneg {pi : W → V} {M H : W → W} {a : ℝ}
    (ha : a ≤ 1 / 2) (S : Finset W) (v : V) :
    0 ≤ inside pi M H a S v := by
  unfold inside
  apply sum_nonneg
  intro p _
  apply div_nonneg
  · exact add_nonneg (delta_nonneg S p (M p))
      (mul_nonneg (by linarith) (delta_nonneg S p (H p)))
  · norm_num

/-- The fiber contributions sum to the two matching cut costs. -/
theorem sum_inside (pi : W → V) (M H : W → W) (a : ℝ)
    (S : Finset W) :
    ∑ v, inside pi M H a S v =
      ((∑ p, delta S p (M p)) + (1 - a) * ∑ p, delta S p (H p)) / 2 := by
  unfold inside
  rw [Finset.sum_fiberwise univ pi]
  rw [← sum_div, sum_add_distrib, ← mul_sum]

omit [Fintype V] in
private theorem fiber_cut_eq_mismatch_card {pi : W → V} {M : W → W}
    (S : Finset W) (v : V) :
    (∑ p ∈ univ.filter (fun p ↦ pi p = v), delta S p (M p)) =
      (fiberMismatches pi M S v).card := by
  unfold fiberMismatches
  rw [← Finset.sum_boole
    (fun p ↦ pi p = v ∧ decide (p ∈ S) ≠ decide (M p ∈ S)) univ]
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : pi p = v <;> simp [delta, hp]

omit [Fintype V] in
/-- A mixed fiber cuts four or more directed edges of the two matchings. -/
theorem mixed_mismatch_four {pi : W → V} {M H : W → W}
    (hM : IsMatching M) (hH : IsMatching H)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hconn : FiberConnected pi M H)
    (S : Finset W) {v : V} (hv : mixed pi S v) :
    4 ≤ (fiberMismatches pi M S v).card + (fiberMismatches pi H S v).card := by
  let d : W → Bool := fun p ↦ if pi p = v then decide (p ∈ S) else false
  let AM : Finset W := univ.filter fun p ↦ d p ≠ d (M p)
  let AH : Finset W := univ.filter fun p ↦ d p ≠ d (H p)
  have hmod := TerminalChains.card_mismatch_add_mod_four hM.1 hH.1 d false
    (fun p hp ↦ (hM.2 p hp).elim) (fun p hp ↦ (hH.2 p hp).elim)
  have hpos : 0 < AM.card + AH.card := by
    by_contra hz
    have hz' : AM.card + AH.card = 0 := Nat.eq_zero_of_not_pos hz
    have hAM : AM = ∅ := card_eq_zero.mp (by omega)
    have hAH : AH = ∅ := card_eq_zero.mp (by omega)
    have hdM : Invariant M d := by
      intro p
      apply Classical.byContradiction
      intro hp
      have hmem : p ∈ AM := by
        simp only [AM, mem_filter, mem_univ, true_and]
        exact fun h ↦ hp h.symm
      rw [hAM] at hmem
      exact not_mem_empty p hmem
    have hdH : Invariant H d := by
      intro p
      apply Classical.byContradiction
      intro hp
      have hmem : p ∈ AH := by
        simp only [AH, mem_filter, mem_univ, true_and]
        exact fun h ↦ hp h.symm
      rw [hAH] at hmem
      exact not_mem_empty p hmem
    obtain ⟨p, q, hpv, hqv, hpS, hqS⟩ := hv
    have hd := hconn d hdM hdH p q (hpv.trans hqv.symm)
    simp [d, hpv, hqv, hpS, hqS] at hd
  have hfour : 4 ≤ AM.card + AH.card := by
    change (AM.card + AH.card) % 4 = 0 at hmod
    omega
  have hAMeq : AM = fiberMismatches pi M S v := by
    ext p
    by_cases hp : pi p = v <;> simp [AM, d, fiberMismatches, hp, hMi p]
  have hAHeq : AH = fiberMismatches pi H S v := by
    ext p
    by_cases hp : pi p = v <;> simp [AH, d, fiberMismatches, hp, hHi p]
  rwa [hAMeq, hAHeq] at hfour

omit [Fintype V] in
private theorem inside_mixed_of_le {pi : W → V} {M H : W → W}
    (hM : IsMatching M) (hH : IsMatching H)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hconn : FiberConnected pi M H) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (S : Finset W) {v : V} (hv : mixed pi S v) :
    2 * (1 - a) ≤ inside pi M H a S v := by
  have hfour := mixed_mismatch_four hM hH hMi hHi hconn S hv
  have hMsum := fiber_cut_eq_mismatch_card (pi := pi) (M := M) S v
  have hHsum := fiber_cut_eq_mismatch_card (pi := pi) (M := H) S v
  have hfourR : (4 : ℝ) ≤ (fiberMismatches pi M S v).card +
      (fiberMismatches pi H S v).card := by
    exact_mod_cast hfour
  have hAMnonneg : (0 : ℝ) ≤ (fiberMismatches pi M S v).card := Nat.cast_nonneg _
  have hAHnonneg : (0 : ℝ) ≤ (fiberMismatches pi H S v).card := Nat.cast_nonneg _
  unfold inside
  rw [← sum_div, sum_add_distrib, ← mul_sum, hMsum, hHsum]
  nlinarith

omit [Fintype V] in
/-- A mixed fiber has internal cut weight one or more. -/
theorem inside_mixed {pi : W → V} {M H : W → W}
    (hM : IsMatching M) (hH : IsMatching H)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hconn : FiberConnected pi M H) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (S : Finset W) {v : V} (hv : mixed pi S v) :
    1 ≤ inside pi M H a S v := by
  have h := inside_mixed_of_le hM hH hMi hHi hconn ha.le ha' S hv
  linarith

omit [Fintype V] in
/-- External edges supply the deficit at an isolated mixed fiber. -/
theorem inside_add_external {pi : W → V} {M H L : W → W}
    (hM : IsMatching M) (hH : IsMatching H)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hconn : FiberConnected pi M H) {a : ℝ} (ha : 0 < a)
    (hL : ∀ p, pi (L p) ≠ pi p) (S : Finset W) {v : V}
    (hv : mixed pi S v)
    (hconstant : ∀ p q, pi p ≠ v → pi q ≠ v → (p ∈ S ↔ q ∈ S)) :
    2 ≤ inside pi M H a S v +
      a * ∑ p ∈ univ.filter (fun p ↦ pi p = v), delta S p (L p) := by
  let A : Finset W := univ.filter fun p ↦ pi p = v
  have hterm (p : W) (hp : p ∈ A) :
      delta S p (H p) ≤ delta S p (L p) + delta S (H p) (L (H p)) := by
    have hpv : pi p = v := (mem_filter.mp hp).2
    have hHpv : pi (H p) = v := (hHi p).trans hpv
    have hLp : pi (L p) ≠ v := fun h ↦ hL p (h.trans hpv.symm)
    have hLHp : pi (L (H p)) ≠ v := fun h ↦ hL (H p) (h.trans hHpv.symm)
    have hsame := hconstant (L p) (L (H p)) hLp hLHp
    have hzero : delta S (L p) (L (H p)) = 0 := by
      simp [delta, hsame]
    have h1 := delta_triangle S p (L p) (H p)
    have h2 := delta_triangle S (L p) (L (H p)) (H p)
    rw [hzero, zero_add, delta_symm S (L (H p)) (H p)] at h2
    linarith
  have hreindex :
      (∑ p ∈ A, delta S (H p) (L (H p))) = ∑ p ∈ A, delta S p (L p) := by
    refine Finset.sum_bij (fun p _ ↦ H p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, mem_filter, mem_univ, true_and] at hp ⊢
      exact (hHi p).trans hp
    · intro p hp q hq heq
      exact hH.1.injective heq
    · intro q hq
      refine ⟨H q, ?_, hH.1 q⟩
      simp only [A, mem_filter, mem_univ, true_and] at hq ⊢
      rw [hHi q]
      exact hq
    · intro p hp
      rfl
  have hsum := sum_le_sum (s := A) fun p hp ↦ hterm p hp
  rw [sum_add_distrib, hreindex] at hsum
  have hfour := mixed_mismatch_four hM hH hMi hHi hconn S hv
  have hMsum := fiber_cut_eq_mismatch_card (pi := pi) (M := M) S v
  have hHsum := fiber_cut_eq_mismatch_card (pi := pi) (M := H) S v
  have hfourR : (4 : ℝ) ≤
      (∑ p ∈ A, delta S p (M p)) + ∑ p ∈ A, delta S p (H p) := by
    rw [hMsum, hHsum]
    exact_mod_cast hfour
  unfold inside
  change 2 ≤
    (∑ p ∈ A, (delta S p (M p) + (1 - a) * delta S p (H p)) / 2) +
      a * ∑ p ∈ A, delta S p (L p)
  rw [← sum_div, sum_add_distrib, ← mul_sum]
  have ha0 := ha.le
  nlinarith

#print axioms mixed_mismatch_four
#print axioms inside_mixed
#print axioms inside_add_external

end

end FundamentalMatch
