import AssignmentDefect
import DoubleChoice
import OppositeCost
import FirstClosure

/-!
# The first closure for integral triple weights

An assignment pairs each triple with a different vertex of that triple.
Two assignments can omit the same vertex in one triple. Their mean
then satisfies all subtour constraints. The common omission gives
the last unit in the bound for an integer objective.
-/

namespace FractionalCuts
open Finset HalfCuts
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A strict bound for pairs of assignments rounds up on the full incidence sum. -/
theorem triple_price_bound (T : I → Finset V) (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (univ.filter fun i => v ∈ T i).card = 3)
    (hsparse : ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      (univ.filter fun i => T i ⊆ S).card ≤ S.card - 2)
    (r : V) (w : I → V → ℤ) (M : ℤ)
    (hp : ∀ f g : I ≃ V, (∀ i, f i ∈ T i) → (∀ i, g i ∈ T i) →
      ∀ v : V, (∀ i, f i = g i → f i = v) →
      2 * (M - 1) < (∑ i, w i (f i)) + ∑ i, w i (g i)) :
    3 * M ≤ ∑ i, ∑ v ∈ T i, w i v := by
  let P := ∑ i, ∑ v ∈ T i, w i v
  have hb (h : I ≃ V) (hh : ∀ i, h i ∈ T i) :
      (∑ i, w i (h i)) ≤ P - 2 * M + 1 := by
    obtain ⟨f,g,hf,hg,hd⟩ := complementary_choices T hthree hdegree h hh
    have hl := hp f g hf hg r (fun i he => ((hd i).2.2 he).elim)
    have he : P = (∑ i, w i (h i)) + ((∑ i, w i (f i)) + ∑ i, w i (g i)) := by
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      obtain ⟨ha,hb,hc⟩ := hd i
      have heq : T i = {h i, f i, g i} := by
        symm
        apply eq_of_subset_of_card_le
        · simp [insert_subset_iff,hh i,hf i,hg i]
        rw [hthree,card_insert_of_not_mem (by simp [ha,hb]),card_pair hc]
      rw [heq,sum_insert (by simp [ha,hb]),sum_pair hc]
    omega
  have htotal : P ≤ 3 * (P - 2 * M + 1) := regular_triple_cost T hthree hdegree w _ hb
  change 3 * M ≤ P
  apply le_of_not_gt
  intro hlt
  have heq : P = 3 * M - 1 := by omega
  have hc (h : I ≃ V) (hh : ∀ i, h i ∈ T i) : (∑ i, w i (h i)) ≤ M := by
    have := hb h hh
    omega
  obtain ⟨i,v,hv,hdef⟩ := assignment_defect T hthree hdegree w M heq hc
  obtain ⟨f,g,hf,hg,hfi,hgi,hd⟩ := double_choice T hthree hdegree hsparse i v hv
  have hl := hp f g hf hg v (by
    intro j hj
    by_cases hji : j = i
    · exact hji ▸ hfi
    exact (hd j hji hj).elim)
  have := hdef f hf hfi
  have := hdef g hg hgi
  omega

/-- Each symmetric integer objective rounds down at a half-integral subtour
point with no new edges. Different objectives can use different points. -/
theorem TripleWeights.unit_rounding {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) (hunit : ∀ i j l, ∃ n : ℕ, 3 * U i j l = n)
    (c : V → V → ℤ) (hs : ∀ a b, c a b = c b a) :
    let C := fun a b => (c a b : ℝ)
    ∃ x, SubtourFeasible x ∧ (∀ a b, ∃ n : ℕ, 2 * x a b = n) ∧
      (∀ a b, x a b ≠ 0 → used U a b ≠ 0) ∧
      objective C x ≤ (⌊objective C (used U)⌋ : ℤ) := by
  intro C
  choose m hm using hunit
  have hc : TripleCounts 1 m := hu.counts (by decide) (by simpa using hm)
  have he : (fun i j l => (m i j l : ℝ) / (3 * (1 : ℕ))) = U := by
    funext i j l
    rw [← hm]
    push_cast
    ring
  let T : CountedCopy m → Finset V := copyTriple
  have ht (i : CountedCopy m) : (T i).card = 3 := i.1.property
  have hd (v : V) : (univ.filter fun i => v ∈ T i).card = 3 := by
    simpa only [Nat.mul_one] using counted_degree hc v
  have hsp (S : Finset V) (hS : 2 ≤ S.card) (hp : S ≠ univ) :
      (univ.filter fun i => T i ⊆ S).card ≤ S.card - 2 := by
    simpa only [Nat.one_mul] using counted_sparse hc S hS hp
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨w,hw⟩ := opposite_prices T ht c hs
  have htotal : (↑(∑ i, ∑ v ∈ T i, w i v) : ℝ) = 3 * objective C (used U) := by
    have h := hc.opposite_cost C
    rw [he,Nat.cast_one,mul_one] at h
    rw [h,Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum]
    exact sum_congr rfl (hw i)
  let b := ⌊objective C (used U)⌋
  apply Classical.byContradiction
  intro hbad
  have hp (f g : CountedCopy m ≃ V) (hf : ∀ i, f i ∈ T i) (hg : ∀ i, g i ∈ T i)
      (v : V) (hfg : ∀ i, f i = g i → f i = v) :
      2 * (b + 1 - 1) < (∑ i, w i (f i)) + ∑ i, w i (g i) := by
    obtain ⟨x,hx,hint,hsup,hcost⟩ := assignment_mean T ht hd hsp f g hf hg v hfg
    have hu' (a b : V) (hab : x a b ≠ 0) : used U a b ≠ 0 := by
      obtain ⟨i,ha,hb⟩ := hsup a b hab
      have hne : a ≠ b := by rintro rfl; exact hab (hx.diag_zero a)
      have hnz : 0 < (univ.filter fun j : CountedCopy m =>
          a ∈ copyTriple j ∧ b ∈ copyTriple j).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,ha,hb⟩⟩
      rw [counted_pair hc hne] at hnz
      rw [← he]
      unfold used
      rw [← sum_div,← Nat.cast_sum]
      positivity
    have hl : (b:ℝ) < objective C x :=
      lt_of_not_ge fun h => hbad ⟨x,hx,hint,hu',h⟩
    have hc' := hcost C
    have hw' (e : CountedCopy m ≃ V) (he : ∀ i, e i ∈ T i) :
        (∑ i, objective (oppositeEdge (T i) (e i)) C) = ↑(∑ i, w i (e i)) := by
      rw [Int.cast_sum]
      exact sum_congr rfl fun i _ => (hw i _ (he i)).symm
    rw [hw' f hf,hw' g hg] at hc'
    rw [add_sub_cancel_right]
    exact_mod_cast (show 2 * (b:ℝ) < ↑(∑ i, w i (f i)) + (↑(∑ i, w i (g i)) : ℝ) by
      linarith)
  have hbound := triple_price_bound T ht hd hsp r w (b+1) hp
  have hreal := Int.cast_le (R := ℝ) |>.mpr hbound
  rw [htotal] at hreal
  push_cast at hreal
  have hlt : objective C (used U) < (b:ℝ) + 1 := Int.lt_floor_add_one _
  linarith

/-- Integral unordered triple weights satisfy each first-round Chvátal–Gomory cut. -/
theorem TripleWeights.unit_first {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) (hunit : ∀ i j l, ∃ n : ℕ, 3 * U i j l = n) :
    FirstClosure (used U) := by
  refine ⟨hu.feasible,?_⟩
  intro c B hs hb
  obtain ⟨x,hx,_,_,hl⟩ := hu.unit_rounding hn hunit (fun i j => -c i j)
    (fun i j => congrArg Neg.neg (hs i j))
  let C := fun i j => (c i j : ℝ)
  have hneg (z : V → V → ℝ) : objective (fun i j => ((-c i j : ℤ):ℝ)) z =
      -objective C z := by
    simp only [objective,C,Int.cast_neg,neg_mul,sum_neg_distrib]
    ring
  rw [hneg,hneg] at hl
  have hlt : -B < ⌊-objective C (used U)⌋ := by
    have h : objective C x < B := hb x hx
    exact_mod_cast (show -(B:ℝ) < (⌊-objective C (used U)⌋ : ℤ) by linarith)
  have h := Int.cast_le (R := ℝ) |>.mpr (Int.add_one_le_of_lt hlt)
  push_cast at h
  change objective C (used U) ≤ _
  linarith [Int.floor_le (-objective C (used U))]

#print axioms TripleWeights.unit_rounding
#print axioms TripleWeights.unit_first
end
end FractionalCuts
