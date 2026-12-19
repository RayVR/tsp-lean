import SquareCounts
import SquareTuning

/-!
# The cost of the two repairs

The two repairs give a total of two copies of each selected optional row
unless the doubled ends disagree. Each other row occurs at most one time
in each walk and only at an unmatched square.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
variable (L : Selection v x a) {D : J → V → Bool} {M : J → I → Bool}

theorem Law.cross_total (hw : Law v x a D M) (i : I) (b : Bool) :
    3 * (∑ p : J × Bool, L.crossUse (D p.1) (M p.1) i b) = 2 * Fintype.card (J × Bool) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,
    Selection.crossUse,sum_add_distrib]
  have hm := hw.match_freq i
  have hd := hw.freq (tip v a i (!(L.opt i)) b)
  omega

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem Law.unit_total (hw : Law v x a D M) (u : V) :
    3 * (∑ p : J × Bool, (1 + bit (D p.1 u))) = 4 * Fintype.card (J × Bool) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,
    sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  simp only [← mul_sum]
  have hd := hw.freq u
  omega

private theorem repaired_count {d : V → Bool} {m : I → Bool} (st : State v x a d m)
    (i : I) (hd : L.b (L.r i) ≠ L.c (L.r i)) (hr : i = L.b (L.r i) ∨ i = L.c (L.r i)) :
    (∑ z, L.rowUse d m z i (L.opt i)) + 2 * bit (gap v a d i) = 2 := by
  have hb : ¬(i = L.b (L.r i) ∧ i = L.c (L.r i)) :=
    fun h => hd (h.1.symm.trans h.2)
  cases he : m i
  · cases hg : gap v a d i <;> simp [Selection.rowUse,Fintype.sum_bool,he,hg,bit]
  have hg : gap v a d i = false := by simp [gap,st.off he]
  simp only [Fintype.sum_bool,Selection.rowUse,Selection.repair,he,hg,hd,true_and,
    ↓reduceIte,Bool.false_eq_true,bit,decide_eq_true_eq]
  split_ifs <;> first | rfl | tauto

theorem Law.row_total [DecidableEq V] (h : Frame v x) (hw : Law v x a D M)
    (ht : ∀ i, L.r i = i → Tuned L D i) (i : I) (s : Bool) :
    3 * (∑ p : J × Bool, L.rowUse (D p.1) (M p.1) p.2 i s) ≤ 2 * Fintype.card (J × Bool) := by
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool]
  by_cases hr : s = L.opt i ∧ L.b (L.r i) ≠ L.c (L.r i) ∧ (i = L.b (L.r i) ∨ i = L.c (L.r i))
  · obtain ⟨rfl,hd,hr⟩ := hr
    have hg : 3 * gapTotal v a D i = Fintype.card J := by
      have hp := ht (L.r i) (L.fixed h i)
      rcases hr with hb | hc
      · exact (congrArg (fun k => 3 * gapTotal v a D k) hb).trans (hp.2 hd).1
      · exact (congrArg (fun k => 3 * gapTotal v a D k) hc).trans (hp.2 hd).2
    have he := sum_congr (s₁ := univ) rfl fun j _ => repaired_count L (hw.valid j) i hd hr
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at he
    unfold gapTotal at hg
    omega
  have hb (j) : (∑ z, L.rowUse (D j) (M j) z i s) + 2 * bit (M j i) ≤ 2 := by
    cases he : M j i
    · cases hg : gap v a (D j) i <;>
        simp [Fintype.sum_bool,Selection.rowUse,he,bit,hg]
      split <;> decide
    by_cases hs : s = L.opt i
    · by_cases hd : L.b (L.r i) = L.c (L.r i)
      · simp [Fintype.sum_bool,Selection.rowUse,Selection.repair,he,hs,hd,bit]
      obtain ⟨hp,hq⟩ := not_or.mp (fun hx => hr ⟨hs,hd,hx⟩)
      simp [Fintype.sum_bool,Selection.rowUse,Selection.repair,he,hs,hp,hq,bit]
    simp [Fintype.sum_bool,Selection.rowUse,he,hs,bit]
  have he := sum_le_sum (s := univ) fun j _ => hb j
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at he
  have hm := hw.match_freq i
  omega

#print axioms Law.row_total
#print axioms Law.cross_total
#print axioms Law.unit_total

end
end SquareAxes
