import SlopeGraph
import LabelRank
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Constant functions from slope sums

Each index gives a different slope in a finite field `K`.
If the sum of all functions is constant at all points `(x, y)`, then each function is constant.
-/

namespace RailBridge
open Finset

/-- Each function along a different slope is constant if the total sum is constant. -/
theorem constant_of_slopes {K I : Type} [Field K] [Fintype K] [Fintype I]
    (a : I → K) (ha : Function.Injective a) (f : I → K → ℝ)
    (hs : ∀ x y : K, (∑ i, f i (y - a i * x)) = ∑ i, f i 0) :
    ∀ i u v, f i u = f i v := by
  classical
  intro i u v
  have hsum : ∀ w : K,
      (Fintype.card K : ℝ) * f i w + ∑ j ∈ univ.erase i, ∑ z : K, f j z =
        ∑ _x : K, ∑ j : I, f j 0 := by
    intro w
    have h1 : (∑ x : K, ∑ j : I, f j (w + a i * x - a j * x)) =
        ∑ _x : K, ∑ j : I, f j 0 :=
      sum_congr rfl fun x _ => hs x (w + a i * x)
    rw [sum_comm, ← add_sum_erase univ _ (mem_univ i)] at h1
    have hfirst : (∑ x : K, f i (w + a i * x - a i * x)) = (Fintype.card K : ℝ) * f i w := by
      simp [add_sub_cancel_right, nsmul_eq_mul]
    have hrest : (∑ j ∈ univ.erase i, ∑ x : K, f j (w + a i * x - a j * x)) =
        ∑ j ∈ univ.erase i, ∑ z : K, f j z := by
      refine sum_congr rfl fun j hj => ?_
      have hne : a i - a j ≠ 0 :=
        sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (ha h).symm
      have harg : ∀ x : K, w + a i * x - a j * x = w + (a i - a j) * x := fun x => by
        ring
      simp_rw [harg]
      exact Equiv.sum_comp ((Equiv.mulLeft₀ _ hne).trans (Equiv.addLeft w)) (f j)
    rw [hfirst, hrest] at h1
    exact h1
  have hmul : (Fintype.card K : ℝ) * f i u = (Fintype.card K : ℝ) * f i v :=
    add_right_cancel ((hsum u).trans (hsum v).symm)
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ hcard hmul

#print axioms constant_of_slopes

end RailBridge

/-!
# Different slope labels

If `p` is a prime number and `7 ≤ p`, two different cities have different labels in a minimum of three rows.
-/

namespace RailBridge.Slope
open Finset

variable {p : ℕ} [Fact p.Prime]

private lemma exists_share_and_miss (S : Finset Row) (hS : 4 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ a : Fin 4,
      i ≠ j ∧ (a = (ends i).1 ∨ a = (ends i).2) ∧
      (a = (ends j).1 ∨ a = (ends j).2) ∧
      a ≠ (ends k).1 ∧ a ≠ (ends k).2 := by
  revert S hS
  decide

private lemma eq_of_same_side (hp : 7 ≤ p) {u v : City p} (hs : u.1 = v.1)
    {i j : Row} (hij : i ≠ j) (hi : label i u = label i v) (hj : label j u = label j v) :
    u = v := by
  rcases u with ⟨su, xu, yu⟩
  rcases v with ⟨sv, xv, yv⟩
  simp only at hs
  subst hs
  simp only [label] at hi hj
  have hsub : ((slope i : ZMod p) - slope j) * (xu - xv) = 0 := by
    linear_combination hj - hi
  have hx : xu = xv := sub_eq_zero.mp <|
    (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (slope_ne hp hij))
  subst hx
  have hy : yu = yv := by linear_combination hi
  subst hy
  rfl

private lemma opposite_side_absurd (hp : 7 ≤ p) {u v : City p}
    (hu : u.1 = false) (hv : v.1 = true)
    {i j k : Row} {a : Fin 4} (hij : i ≠ j)
    (hai : a = (ends i).1 ∨ a = (ends i).2) (haj : a = (ends j).1 ∨ a = (ends j).2)
    (hak1 : a ≠ (ends k).1) (hak2 : a ≠ (ends k).2)
    (hi : label i u = label i v) (hj : label j u = label j v) (hk : label k u = label k v) :
    False := by
  let e : Edge p := (a, u.2)
  have he_i : e ∈ color p i := by simp [e, color, hai]
  have he_j : e ∈ color p j := by simp [e, color, haj]
  have hge1 : (graph p e).1 = u := Prod.ext hu.symm rfl
  have hw_i : label i (graph p e).2 = label i v := by
    rw [← label_edge i e he_i, hge1, hi]
  have hw_j : label j (graph p e).2 = label j v := by
    rw [← label_edge j e he_j, hge1, hj]
  have hwv : (graph p e).2 = v :=
    eq_of_same_side hp hv.symm hij hw_i hw_j
  rw [← hwv] at hk
  rcases u with ⟨su, x, y⟩
  simp only at hu
  subst hu
  simp only [label, graph, shift, slope, e, Prod.fst_add, Prod.snd_add,
    Nat.cast_add, Bool.false_eq_true, ↓reduceIte] at hk
  have hfac : ((t a : ZMod p) - t (ends k).1) * ((t a : ZMod p) - t (ends k).2) = 0 := by
    linear_combination -hk
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact t_ne hp hak1 (sub_eq_zero.mp h1)
  · exact t_ne hp hak2 (sub_eq_zero.mp h2)

theorem distinct_labels (hp : 7 ≤ p) {u v : City p} (hne : u ≠ v) :
    3 ≤ (univ.filter fun i : Row => label i u ≠ label i v).card := by
  by_contra hlt
  set S : Finset Row := univ.filter fun i : Row => label i u = label i v
  have hsum : S.card + (univ.filter fun i : Row => label i u ≠ label i v).card = 6 := by
    simpa [S] using
      (filter_card_add_filter_neg_card_eq_card (s := (univ : Finset Row))
        (p := fun i : Row => label i u = label i v))
  have hS : 4 ≤ S.card := by omega
  rcases exists_share_and_miss S hS with ⟨i, hiS, j, hjS, k, hkS, a, hij, hai, haj, hak1, hak2⟩
  have hi : label i u = label i v := (mem_filter.mp hiS).2
  have hj : label j u = label j v := (mem_filter.mp hjS).2
  have hk : label k u = label k v := (mem_filter.mp hkS).2
  by_cases hs : u.1 = v.1
  · exact hne (eq_of_same_side hp hs hij hi hj)
  · cases hu : u.1 <;> cases hv : v.1
    · exact hs (hu.trans hv.symm)
    · exact opposite_side_absurd hp hu hv hij hai haj hak1 hak2 hi hj hk
    · exact opposite_side_absurd hp hv hu hij hai haj hak1 hak2 hi.symm hj.symm hk.symm
    · exact hs (hu.trans hv.symm)

#print axioms distinct_labels

end RailBridge.Slope

/-!
# Separation without an order of pairs

The six slopes give independent label spaces modulo the constants.
Each pair of different cities has different labels for three or more slopes.
-/

namespace RailBridge.Slope
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem independent (hp : 7 ≤ p) :
    Separates (graph p) (color p) (fun (_ : Unit) (_ : Row) => (1 : ℝ)) := by
  intro f hf hsum
  let a : Row → ZMod p := fun i => slope i
  let F : Row → ZMod p → ℝ := fun i y => f i (false, 0, y)
  have ha : Function.Injective a := fun _ _ h => Classical.byContradiction fun hne => slope_ne hp hne h
  have hx (x y : ZMod p) : (∑ i, F i (y - a i * x)) = ∑ i, F i 0 := by
    have h := hsum () (false, x, y) (false, 0, 0)
    simp only [one_mul] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i _
    simpa [F, a, label] using (component hp i (f i) (hf i) (false, x, y)).symm
  intro i u v
  rw [component hp i (f i) (hf i) u, component hp i (f i) (hf i) v]
  exact constant_of_slopes a ha F hx i _ _

theorem color_bound (hp : 7 ≤ p) :
    RankBound (graph p) (color p) (fun _ => 1/3) (1/3) := by
  intro α _ h f hc hf
  exact (independent hp).bound (fun _ => 1/3) (w := 1/3) (t := 1/3)
    (by norm_num) (fun _ => le_rfl) (by simp) h f hc hf

theorem first_misses (hp : 7 ≤ p) (F : Finset (City p × City p)) (r : City p × City p → ℕ)
    (hc : Connected id F) :
    ∃ e ∈ F, 3 ≤ (univ.filter fun i => FirstMiss (graph p) (color p i) F r e).card := by
  let D := F.filter fun e => e.1 ≠ e.2
  have hd : D.Nonempty := by
    by_contra h
    have hz : ∀ e ∈ F, (id e).1.1 = (id e).2.1 := by
      intro e he
      exact congrArg Prod.fst (by
        by_contra hn
        exact h ⟨e, mem_filter.mpr ⟨he, hn⟩⟩)
    exact Bool.false_ne_true (hc Prod.fst hz (false, 0, 0) (true, 0, 0))
  obtain ⟨e, he, hmin⟩ := exists_min_image D r hd
  obtain ⟨heF, hne⟩ := mem_filter.mp he
  refine ⟨e, heF, (distinct_labels hp hne).trans (card_le_card ?_)⟩
  intro i hi
  have hi' := (mem_filter.mp hi).2
  let z : City p → Bool := fun v => decide (label i v = label i e.1)
  refine mem_filter.mpr ⟨mem_univ _, z, ?_, ?_, ?_⟩
  · intro b hb
    simp [z, label_edge i b hb]
  · simp [z, Ne.symm hi']
  · intro d hd hdiff
    exact hmin d (mem_filter.mpr ⟨hd, fun h => hdiff (congrArg z h)⟩)

#print axioms independent
#print axioms color_bound
#print axioms first_misses

end RailBridge.Slope

/-!
# The rank bound is more general than a choice of order

These three partitions meet the rank limit and all local rates.
No order of pairs works for the same three partitions.
-/

namespace RailBridge.Slope
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private theorem total : (∑ _i : Fin 3, (1 : ℝ)/3) = 1 := by norm_num

theorem quartic (hp : 7 ≤ p) : Paired.Quartic (graph p) := by
  refine ⟨star_degree p, ?_⟩
  exact four_cut_of_rank total (unique_color p) (color_even p) (color_bound hp)

theorem paint_rank (hp : 7 ≤ p) :
    Paired.ColorRank (graph p) (fun _ => 1/3) (paint p) := by
  unfold Paired.ColorRank
  simp only [paint_color]
  exact color_bound hp

theorem marked (hp : 7 ≤ p) : Paired.Marked (graph p) := by
  intro A B hAB
  refine ⟨Fin 3, inferInstance, fun _ => 1/3, paint p, by intro; norm_num, total,
    paint_parity p, paint_rank hp, ?_, ?_⟩
  · intro v
    exact paint_sep p v (hAB v).1 (hAB v).2.1 (hAB v).2.2
  · intro v e he f hf
    by_cases h : e = f
    · subst f
      norm_num [Paired.sep, Paired.rate, Paired.diff]
    · exact (paint_sep p v he hf h).le

theorem no_order (hp : 7 ≤ p) :
    ¬ Paired.Ordered (graph p) (fun _ => 1/3) (paint p) := by
  rintro ⟨F, r, hc, hl⟩
  obtain ⟨e, he, hm⟩ := first_misses hp F r hc
  have hs : (∑ i, (1:ℝ)/3 * Paired.loss (graph p) (paint p i) F r e) =
      1/3 * ((univ.filter fun i => FirstMiss (graph p) (color p i) F r e).card : ℝ) := by
    rw [← mul_sum]
    congr 1
    rw [← sum_boole, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by
      rw [← paint_color p (i,b)]
  have hl' := hl e he
  rw [hs] at hl'
  have hm' : (3:ℝ) ≤ (univ.filter fun i => FirstMiss (graph p) (color p i) F r e).card :=
    by exact_mod_cast hm
  linarith

#print axioms quartic
#print axioms paint_rank
#print axioms marked
#print axioms no_order

end RailBridge.Slope
