import SixBlocks.PinchRank

/-!
# Transfer the repair budget to a common new city

Let a bound the repair count on either old edge and b the new bound
on each half. The two old counts and the number of missed rows must
fit in four times b. Each unchanged edge keeps its own bound.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Paired PairRank

variable {V D K : Type} [Fintype V] [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
    {g : D ⊕ K × Bool → V × V}
    {a b m : ℕ}

private theorem two_halves (hab : a ≤ b) (p : Bool → Prop) [DecidablePred p] :
    (if ∃ s, p s then a else 0) ≤ ∑ s, if p s then b else 0 := by
  split
  · rename_i h
    obtain ⟨s,hs⟩ := h
    have hn := single_le_sum (s := univ) (f := fun s => if p s then b else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ s)
    dsimp only at hn
    rw [if_pos hs] at hn
    exact hab.trans hn
  exact Nat.zero_le _

private theorem four_halves (hab : a ≤ b) (hm : 2*a + m ≤ 4*b)
    (p : Bool → Bool → Prop) [∀ t, DecidablePred (p t)] :
    (∑ t, if ∃ s, p t s then a else 0) + (if ∀ t s, p t s then m else 0) ≤
      ∑ t, ∑ s, if p t s then b else 0 := by
  by_cases hp : ∀ t s, p t s
  · rw [if_pos hp]
    simp [hp,Fintype.sum_bool]
    omega
  rw [if_neg hp,add_zero]
  exact sum_le_sum fun t _ => two_halves hab (p t)

theorem paid_halves (hab : a ≤ b) (hm : 2*a + m ≤ 4*b)
    (P : Finset (D ⊕ (K × Bool) × Bool)) (w : D → ℕ) :
    (∑ e ∈ charged P, Sum.elim w (fun _ => a) e) + (∑ _ ∈ four_paid P, m) ≤
      ∑ e ∈ P, Sum.elim w (fun _ => b) e := by
  conv_rhs => rw [← univ_inter P,← filter_mem_eq_inter,sum_filter,Fintype.sum_sum_type]
  rw [charged,sum_disj_sum,four_paid,sum_filter,sum_filter,sum_filter,add_assoc]
  refine Nat.add_le_add_left ?_ _
  simp only [Fintype.sum_prod_type,Sum.elim_inr]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact four_halves hab hm (fun t s => Sum.inr ((i,t),s) ∈ P)

#print axioms paid_halves

variable {I : Type} [Fintype I] {x : I → D ⊕ K × Bool → Bool}
    {Z : I × Bool → Finset (D ⊕ K × Bool)} {w : D → ℕ}

theorem pinch_repairs [Nonempty V] (ha : Connected g univ)
    (hc : ∀ j : I × Bool, Connected g (color (x j.1) j.2 ∪ Z j))
    (hw : ∀ e, copies Z (.inl e) ≤ w e) (hz : ∀ u, copies Z (.inr u) ≤ a)
    (hd : ∀ i : K, (∑ j : I × Bool, if ∀ t, x j.1 (.inr (i,t)) ≠ j.2 then 1 else 0 : ℕ) ≤ m)
    (hab : a ≤ b) (hm : 2*a + m ≤ 4*b) :
    ∃ Y : I × Bool → Finset (D ⊕ (K × Bool) × Bool),
      (∀ j, Connected (pinch g) (color (strands (x j.1)) j.2 ∪ Y j)) ∧
      ∀ e, copies Y e ≤ Sum.elim w (fun _ => b) e := by
  classical
  let S (j : I × Bool) := color (strands (x j.1)) j.2
  refine (repair_counts_iff (g := fun _ => pinch g) (S := S)
    (b := Sum.elim w (fun _ => b)) (fun _ => pinch_connected ha)).mp ?_
  intro P f hf
  have h (j : I × Bool) : (univ.image (f j)).card - 1 ≤
      (Z j ∩ charged P).card +
      ∑ i ∈ four_paid P, if ∀ t, x j.1 (.inr (i,t)) ≠ j.2 then 1 else 0 :=
    (pinch_labels ha (x j.1) j.2 P _ (hf j)).trans
      (Nat.add_le_add_right (repair_rank_le ha (hc j) _) _)
  refine (sum_le_sum (s := univ) fun j _ => h j).trans (le_trans ?_ (paid_halves hab hm P w))
  rw [sum_add_distrib,← copies_sum,sum_comm (s := univ) (t := four_paid P)]
  refine Nat.add_le_add (sum_le_sum ?_) (sum_le_sum fun i _ => hd i)
  rintro (e|u) _
  · exact hw e
  exact hz u

#print axioms pinch_repairs

end
end RailBridge.SixBlock
