import GapTour
import AverageRepair

/-!
# Selection of a set with a low sum

Weights `p` on a group of sets have sum `1`.
If each item occurs with total weight `1 / 3` or less, one set has a sum that is `1 / 3` of the total or less.
Three disjoint sets obey this limit when each set has weight `1 / 3`.
-/

namespace CircuitSwitch

open Finset

/-- If each item occurs with weight `1 / 3` or less, one set `M j` has a sum that is `1 / 3` of the total or less. -/
theorem choose_marks {J E : Type} [Fintype J] [Fintype E] [DecidableEq E]
    (M : J → Finset E) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hm : ∀ e, 3 * (∑ j, if e ∈ M j then p j else 0) ≤ 1)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ j, 3 * (∑ e ∈ M j, w e) ≤ ∑ e, w e := by
  obtain ⟨j, hj⟩ :=
    AverageRepair.exists_le_weighted_average hp ht (f := fun j => 3 * ∑ e ∈ M j, w e)
  refine ⟨j, ?_⟩
  calc
    3 * ∑ e ∈ M j, w e ≤ ∑ k, p k * (3 * ∑ e ∈ M k, w e) := hj
    _ = ∑ k, ∑ e, if e ∈ M k then 3 * p k * w e else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, mul_sum, sum_ite_mem, univ_inter]
      exact sum_congr rfl fun e _ => by ring
    _ = ∑ e, ∑ k, if e ∈ M k then 3 * p k * w e else 0 := sum_comm
    _ = ∑ e, (3 * ∑ k, if e ∈ M k then p k else 0) * w e := by
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun k _ => by split_ifs <;> ring
    _ ≤ ∑ e, 1 * w e :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hm e) (hw e)
    _ = ∑ e, w e := by simp

/-- Three disjoint sets obey the `1 / 3` limit for each item when each set has weight `1 / 3`. -/
theorem three_marks {E : Type} [DecidableEq E]
    (M : Fin 3 → Finset E) (hd : ∀ j k, j ≠ k → Disjoint (M j) (M k)) :
    ∀ e, 3 * (∑ j, if e ∈ M j then (1/3:ℝ) else 0) ≤ 1 := by
  intro e
  have hle : (univ.filter fun j => e ∈ M j).card ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => ?_
    by_contra hne
    exact disjoint_left.mp (hd j k hne) (mem_filter.mp hj).2 (mem_filter.mp hk).2
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hle' : ((univ.filter fun j => e ∈ M j).card : ℝ) ≤ 1 := by exact_mod_cast hle
  linarith

#print axioms choose_marks
#print axioms three_marks

end CircuitSwitch

/-!
## The four-thirds bound from four active ports

The cyclic order and the positions of the marks determine the two choices at each site.
A probability of at most one third for each rail suffices.
-/

namespace CircuitSwitch

open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts
open TourCertificate TSPRealTours

variable {I E W J : Type} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Fintype J]
    (C : Equiv.Perm (E × Bool)) (M : J → Finset E)
    (hs : ∀ j, ∃ a : I × Fin 4 → E × Bool, Gaps C (M j) a ∧ Protected (Gaps.rail a))
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hm : ∀ e, 3 * (∑ j, if e ∈ M j then p j else 0) ≤ 1)

include hs hp ht hm

theorem gap_metric [Nontrivial W] (r : W) (L : E → List W)
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (c : W → W → ℝ) (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v z, c u z ≤ c u v + c v z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2) := by
  have hn (x y) : 0 ≤ c x y := by linarith only [cs x y,cz x,ct x y x]
  let w := fun z => c (portCity r L z) (portCity r L (C z))
  have hu (z) : 0 ≤ Gaps.tip C w z := le_min (hn _ _) (hn _ _)
  obtain ⟨j,hj⟩ := choose_marks M p hp ht hm
    (fun e => 2 * line c (L e) + (Gaps.tip C w (e,false) + Gaps.tip C w (e,true)))
    (fun e => add_nonneg (mul_nonneg (by norm_num) (line_nonneg c hn (L e)))
      (add_nonneg (hu _) (hu _)))
  obtain ⟨a,ha,h⟩ := hs j
  exact ha.tour h r L hcover hL c cs cz ct hj

/-- One list of tours works for all metrics, with exact edge counts before shortcuts. -/
theorem gap_expansion (hd : ∀ z : E × Bool, z.1 ≠ (C z).1) (r : W) (L : E → List W) (hall : ∀ e, (L e).Nodup)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e) (hL : ∀ e, 2 ≤ (L e).length)
    (hcard : 3 ≤ Fintype.card W) :
    ∃ x : W → W → ℝ, SubtourFeasible x ∧
      (∀ c : W → W → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L C c / 2) ∧
      ∃ t : ℕ, 0 < t ∧ EqualTours r x t ∧ ∃ F : Fin (3*t) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * t * x u v := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hb := gap_metric C M hs p hp ht hm r L hcover hL
  have h4 := CyclePorts.four_of_bound C r L hdisj hcover (fun i => Nat.le_of_succ_le (hL i)) hb
  exact CyclePorts.expansion_of_bound C hd h4 r L hall hdisj hcover hL hcard hb

#print axioms gap_metric
#print axioms gap_expansion

end CircuitSwitch
