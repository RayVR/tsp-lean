import SquareSwitch.Charges
import SquareSwitch.Trim

/-!
# The repair bound at every price level

The expected rank of the mixed row uses the part of the edge budget
that the two original factors leave available.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {k : ℕ} {u w : E → ℕ} {i : I} {P : Finset E}

variable [Fintype V] [Nonempty V] [Fintype I]

theorem Rates.average (hr : s.Rates k u w) (hg : Quartic g)
    (hw : ∀ A, Wide g w (12*k) (s.row A)) (P : Finset E) :
    48*k * (∑ A, count (repairRank g (s.row A) P)) ≤
      Fintype.card (Finset I) * ∑ e ∈ P, allowance k u e := by
  choose f hf using fun A => labels (connected_of_four_cuts hg.cuts) (s.row A) P
  let D := s.offset P
  let F (A) := 6*k * count (repairRank g (s.row A) P)
  let H (A : Finset I) (i : I) := s.feeSum (changes g (f (A ∆ D))) w i
  have hu : ∀ A i, i ∈ s.paired k u w P →
      2 * (H A i + H (A ∆ {i}) i) ≤ s.feeSum P (allowance k u) i := by
    intro A i hi
    have h : (A ∆ {i}) ∆ D = (A ∆ D) ∆ {i} := by
      rw [symmDiff_assoc,symmDiff_comm ({i} : Finset I),← symmDiff_assoc]
    unfold H
    rw [h]
    exact hr.paired_bound hg hi (hf _) (hf _)
  have hc (A) : 2 * F (A ∆ D) ≤ ∑ i, H A i := by
    unfold H F
    rw [s.sum_feeSum,← mul_assoc,← mul_assoc]
    exact (hf _).lower (hw _)
  have ht := mean_bound (f := fun A => F (A ∆ D)) (g := H)
    (s.feeSum P (allowance k u)) hc hu
    (fun A i hi => hr.open_bound (A := A) hg hi (hf _) (hf _))
    (fun A i _ => hr.edge_bound (hf _) i)
  rw [s.sum_feeSum,sum_flips D F] at ht
  unfold F at ht
  rw [← mul_sum,← mul_assoc,← mul_assoc] at ht
  exact ht

theorem joint (s : Switches g I) (hg : Quartic g) (hw : s.WideRows) (P : Finset E) :
    2 * (Fintype.card (Finset I) * (∑ b, repairRank g (color s.first b) P) +
      4 * ∑ A, repairRank g (s.row A) P) ≤ Fintype.card (Finset I) * (P.card - 4) := by
  obtain ⟨k,u,w,hr,hx,hy⟩ := hw
  have hc := connected_of_four_cuts hg.cuts
  have hm (A) : 12*k*count (repairRank g (s.row A) P) ≤ ∑ e ∈ P, w e := by
    obtain ⟨f,hf⟩ := labels hc (s.row A) P
    exact (hf.bound (hy A)).trans (sum_le_sum_of_subset sdiff_subset)
  refine reserve (fun A => repairRank g (s.row A) P) k _ _ (∑ e ∈ P, u e)
    (∑ e ∈ P, allowance k u e) hr.pos ?_ ?_ (base hc s.first hx P) ?_ ?_ (hr.average hg hy P)
  · rw [← sum_add_distrib]
    have he (e) : u e + allowance k u e = 6*k := by
      have := hr.fixed e
      unfold allowance
      omega
    simp [he,mul_comm]
  · rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    have := hr.fixed e
    unfold allowance
    omega
  · exact fun A => (hm A).trans (sum_le_sum fun e _ => hr.share e)
  intro A
  refine (hm A).trans ?_
  simpa only [sum_const,smul_eq_mul,mul_comm P.card] using
    sum_le_sum (s := P) fun e _ => hr.mixed e

omit [Fintype V] [Nonempty V] in
theorem other (s : Switches g I) (A : Finset I) : color (s.mixed A) false = s.row (A ∆ univ) := by
  ext e
  by_cases h : s.idx e ∈ A <;> cases b : s.bit e <;>
    simp [row,color,mixed,mem_symmDiff,h,b]

#print axioms joint

end Switches

end
end RailBridge.SquareSwitch
