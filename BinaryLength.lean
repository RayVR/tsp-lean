import CapAlternation
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Normed.Group.Seminorm

/-!
# The minimum length of a sum of binary vectors

Give a price to each generator. The minimum total price on its span
extends to a group seminorm on the full binary space.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {E J : Type} [Fintype E] {w : E → ℝ}

theorem twice (x : J → 𝔽) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

private theorem combine [DecidableEq E] (Y : E → J → 𝔽) (P Q : Finset E) :
    ∑ e ∈ symmDiff P Q, Y e = (∑ e ∈ P, Y e) + ∑ e ∈ Q, Y e := by
  funext j
  simp only [sum_apply,Pi.add_apply]
  exact sum_symmDiff P Q (fun e => Y e j)

omit [Fintype E] in
private theorem bill [DecidableEq E] (hw : ∀ e, 0 ≤ w e) (P Q : Finset E) :
    ∑ e ∈ symmDiff P Q, w e ≤ (∑ e ∈ P, w e) + ∑ e ∈ Q, w e := by
  rw [← sum_union_inter]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun e _ => hw e))
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hw e)
  intro e he
  simp only [mem_symmDiff] at he
  simp only [mem_union]
  tauto

/-- Repetitions of a generator can cancel in pairs. -/
theorem represent {A : Type} (Y : E → J → 𝔽) (f : A → E) (s : Finset A) :
    ∃ P : Finset E, (∑ e ∈ P, Y e) = ∑ i ∈ s, Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,hP⟩ := ih
    exact ⟨symmDiff {f i} P,by rw [combine,sum_singleton,hP,sum_insert hi]⟩

open Classical

private theorem cheapest (Y : E → J → 𝔽) (hw : ∀ e, 0 ≤ w e) (x : J → 𝔽) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ ∑ e, w e ∧
      (∀ P : Finset E, (∑ e ∈ P, Y e) = x → a ≤ ∑ e ∈ P, w e) ∧
      ((∃ P : Finset E, (∑ e ∈ P, Y e) = x) →
        ∃ P : Finset E, (∑ e ∈ P, Y e) = x ∧ (∑ e ∈ P, w e) = a) ∧
      (a < ∑ e, w e → ∃ P : Finset E, (∑ e ∈ P, Y e) = x) := by
  by_cases h : ∃ P : Finset E, (∑ e ∈ P, Y e) = x
  · obtain ⟨P,hP⟩ := h
    obtain ⟨Q,hQ,hl⟩ := exists_min_image
      (univ.filter fun R : Finset E => (∑ e ∈ R, Y e) = x)
      (fun R => ∑ e ∈ R, w e) ⟨P,mem_filter.mpr ⟨mem_univ _,hP⟩⟩
    exact ⟨_,sum_nonneg (s := Q) fun e _ => hw e,
      sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun e _ _ => hw e,
      fun R hr => hl R (mem_filter.mpr ⟨mem_univ _,hr⟩),
      fun _ => ⟨Q,(mem_filter.mp hQ).2,rfl⟩,fun _ => ⟨P,hP⟩⟩
  exact ⟨_,sum_nonneg fun e _ => hw e,le_rfl,fun P hp => (h ⟨P,hp⟩).elim,
    fun ha => (h ha).elim,fun ht => (lt_irrefl _ ht).elim⟩

/-- The seminorm agrees with the minimum price wherever a representation exists. -/
theorem length_exists (Y : E → J → 𝔽) (hw : ∀ e, 0 ≤ w e) :
    ∃ L : AddGroupSeminorm (J → 𝔽), (∀ e, L (Y e) ≤ w e) ∧
      ∀ x, (∃ P : Finset E, (∑ e ∈ P, Y e) = x) →
        ∃ P : Finset E, (∑ e ∈ P, Y e) = x ∧ (∑ e ∈ P, w e) = L x := by
  choose a ha hM hl hr hd using cheapest Y hw
  have hz : a 0 = 0 := le_antisymm (by simpa using hl 0 ∅ (by simp)) (ha 0)
  have ht (x y) : a (x + y) ≤ a x + a y := by
    by_cases h : a x + a y < ∑ e, w e
    · obtain ⟨P,hP,hp⟩ := hr x (hd x (by linarith [ha y]))
      obtain ⟨Q,hQ,hq⟩ := hr y (hd y (by linarith [ha x]))
      rw [← hp,← hq]
      exact (hl _ _ (by rw [combine,hP,hQ])).trans (bill hw P Q)
    exact (hM _).trans (le_of_not_gt h)
  have hn (x : J → 𝔽) : a (-x) = a x := congrArg a (neg_eq_of_add_eq_zero_right (twice x))
  refine ⟨⟨a,hz,ht,hn⟩,?_,hr⟩
  intro e
  simpa using hl _ {e} (sum_singleton Y e)

#print axioms length_exists

end
end RailBridge.Transport
