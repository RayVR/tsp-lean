import CutFee
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simultaneous connection of a finite family of graphs

Each state has its own free edges.
One upper bound on the mean use of each edge applies to the whole family.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]
    {ends : I → E → V × V} {S : I → Finset E} {p : I → ℝ} {b : E → ℝ}

def PartitionBounds (ends : I → E → V × V) (S : I → Finset E)
    (p : I → ℝ) (b : E → ℝ) : Prop :=
  ∀ (P : Finset E) (g : I → V → V),
    (∀ i e, e ∈ S i ∨ e ∉ P → g i (ends i e).1 = g i (ends i e).2) →
    (∑ i, p i * (((univ.image (g i)).card - 1 : ℕ) : ℝ)) ≤ ∑ e ∈ P, b e

/-- For a fixed cost, test only the sets above its price levels. -/
theorem joint_fee_levels (hall : ∀ i, Connected (ends i) univ)
    (hp : ∀ i, 0 ≤ p i) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ P : Finset E, P = univ.filter (fun e => t < w e) →
      ∀ g : I → V → V, (∀ i e, e ∈ S i ∨ e ∉ P → g i (ends i e).1 = g i (ends i e).2) →
        (∑ i, p i * (((univ.image (g i)).card - 1 : ℕ) : ℝ)) ≤ ∑ e ∈ P, b e) :
    ∃ F : I → Finset E, (∀ i, Connected (ends i) (S i ∪ F i)) ∧
      (∑ i, p i * ∑ e ∈ F i, w e) ≤ ∑ e, b e * w e := by
  classical
  induction hn : (univ.filter fun e => 0 < w e).card using Nat.strong_induction_on
      generalizing w with
  | h n ih =>
    let P := univ.filter fun e => 0 < w e
    let Z := Pᶜ
    have hZ (e) (he : e ∈ Z) : w e = 0 := by
      have h' : ¬ 0 < w e := by simpa [Z, P] using he
      exact le_antisymm (not_lt.mp h') (hw e)
    by_cases hP : P.Nonempty
    · obtain ⟨x, hx, hmin⟩ := exists_min_image P w hP
      have hx₀ : 0 < w x := (mem_filter.mp hx).2
      let v := fun e => if e ∈ P then w e - w x else 0
      have hv (e) : 0 ≤ v e := by
        unfold v
        split
        · exact sub_nonneg.mpr (hmin _ ‹_›)
        · exact le_rfl
      have hlt : (univ.filter fun e => 0 < v e).card < n := by
        rw [← hn]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          apply Classical.byContradiction
          intro hh
          have he' := (mem_filter.mp he).2
          change e ∉ P at hh
          simp [v, hh] at he'
        · intro he
          have hm : x ∈ univ.filter fun e => 0 < v e := he.symm ▸ hx
          simp [v, hx] at hm
      obtain ⟨F, hF, hFcost⟩ := ih _ hlt v hv (by
        intro t ht Q hQ
        apply h (t + w x) (add_nonneg ht hx₀.le) Q
        rw [hQ]
        ext e
        by_cases he : e ∈ P
        · simp [v,he,lt_sub_iff_add_lt]
        · have hzero := hZ e (mem_compl.mpr he)
          simp [v,he,hzero,not_lt.mpr ht,not_lt.mpr (add_nonneg ht hx₀.le)]) rfl
      have hconn (i) : Connected (ends i) ((S i ∪ Z) ∪ F i) := by
        apply connected_mono (hF i)
        intro e he
        rcases mem_union.mp he with h₀ | h₀
        · exact mem_union_left _ (mem_union_left _ h₀)
        · exact mem_union_right _ h₀
      choose K hsub hK g hg hcard using fun i => cutFee_small_completion
        (S i ∪ Z) (F i) (hconn i)
      have hpart := h 0 le_rfl P rfl g (fun i e he => hg i e (mem_union.mpr
        (he.imp_right fun h₀ => mem_compl.mpr h₀)))
      have hbound (i) : (∑ e ∈ Z ∪ K i, w e) ≤
          (∑ e ∈ F i, v e) + (((univ.image (g i)).card - 1 : ℕ) : ℝ) * w x := by
        have hdisj : Disjoint Z (K i) := disjoint_left.mpr fun e he hk =>
          (mem_sdiff.mp (hsub i hk)).2 (mem_union_right _ he)
        have hkf : K i ⊆ F i := (hsub i).trans sdiff_subset
        rw [sum_union hdisj, sum_eq_zero hZ, zero_add]
        calc
          _ = ∑ e ∈ K i, (v e + w x) := by
            refine sum_congr rfl fun e he => ?_
            have hep : e ∈ P := by
              apply Classical.byContradiction
              intro hn'
              exact (mem_sdiff.mp (hsub i he)).2 (mem_union_right _ (mem_compl.mpr hn'))
            simp [v, hep]
          _ ≤ _ := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul]
            refine add_le_add (sum_le_sum_of_subset_of_nonneg hkf (fun e _ _ => hv e)) ?_
            apply mul_le_mul_of_nonneg_right _ hx₀.le
            exact_mod_cast (show (K i).card ≤ (univ.image (g i)).card - 1 by
              have := hcard i
              omega)
      have hwv : (∑ e, b e * w e) = (∑ e, b e * v e) + (∑ e ∈ P, b e) * w x := by
        have hsum : (∑ e ∈ P, b e) = ∑ e, if e ∈ P then b e else 0 := by
          rw [← sum_filter]
          simp
        rw [hsum, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases he : e ∈ P
        · rw [if_pos he, show v e = w e - w x by simp [v, he]]
          ring
        · simp [v, he, hZ e (mem_compl.mpr he)]
      refine ⟨fun i => Z ∪ K i, fun i => by rw [← union_assoc]; exact hK i, ?_⟩
      have hu := sum_le_sum (s := univ)
        fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hp i)
      simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul] at hu
      rw [hwv]
      exact hu.trans (add_le_add hFcost (mul_le_mul_of_nonneg_right hpart hx₀.le))
    · have hz (e) : w e = 0 := hZ e (by simp [Z, not_nonempty_iff_eq_empty.mp hP])
      exact ⟨fun _ => univ, fun i => connected_mono (hall i) (subset_union_right), by simp [hz]⟩

#print axioms joint_fee_levels

theorem joint_fee (hall : ∀ i, Connected (ends i) univ)
    (hp : ∀ i, 0 ≤ p i) (h : PartitionBounds ends S p b)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ F : I → Finset E, (∀ i, Connected (ends i) (S i ∪ F i)) ∧
      (∑ i, p i * ∑ e ∈ F i, w e) ≤ ∑ e, b e * w e :=
  joint_fee_levels hall hp w hw fun _ _ P _ => h P

#print axioms joint_fee

end
end RailBridge
