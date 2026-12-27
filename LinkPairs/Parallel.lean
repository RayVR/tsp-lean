import SixBlocks.Tours

/-!
# Two colors on parallel links

A pair of different colors is absent from just one of the six rows.
Thus a spanning set of links, each with a parallel edge of another
color, can pay for one copy of the list.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

/-- Each edge in the set has a parallel edge of another color.
The parallel edge need not belong to the set. -/
def OtherColor (g : E → V × V) (k : E → Fin 4) (A : Finset E) : Prop :=
  ∀ e ∈ A, ∃ d, s((g e).1,(g e).2) = s((g d).1,(g d).2) ∧ k e ≠ k d

private theorem missed_once (x y : Fin 4) (h : x ≠ y) :
    ∑ i : Fin 3 × Bool, (if pattern i.1.succ x ≠ i.2 ∧ pattern i.1.succ y ≠ i.2
      then 1 else 0 : ℕ) = 1 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [Fintype.sum_bool]
  revert x y
  decide

omit [Fintype V] in
theorem OtherColor.rank {A : Finset E} (h : OtherColor g k A)
    (hc : Connected g A) (P : Finset E) :
    ∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P ≤ (A ∩ P).card := by
  let X (i : Fin 3 × Bool) := color (cut k i.1) i.2
  let missing (i : Fin 3 × Bool) (e : E) :=
    ∀ d, s((g e).1,(g e).2) = s((g d).1,(g d).2) → d ∉ X i
  let F (i) := A.filter (missing i)
  have hconn (i) : Connected g (X i ∪ F i) := by
    intro f hf
    apply hc
    intro e he
    by_cases hm : missing i e
    · exact hf e (mem_union_right _ (mem_filter.mpr ⟨he,hm⟩))
    unfold missing at hm
    push_neg at hm
    obtain ⟨d,hd,hm⟩ := hm
    have hh := hf d (mem_union_left _ hm)
    rcases Sym2.eq_iff.mp hd with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂]
    rw [h₁,h₂,hh]
  have hh (i) : repairRank g (X i) P ≤
      ∑ e ∈ A ∩ P, (if missing i e then 1 else 0 : ℕ) := by
    rw [← card_filter,← filter_inter]
    exact repair_rank_le (connected_mono hc (subset_univ _)) (hconn i) P
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [sum_comm]
  have hstep (e) (he : e ∈ A ∩ P) :
      ∑ i, (if missing i e then 1 else 0 : ℕ) ≤ 1 := by
    obtain ⟨d,hd,hk⟩ := h e (mem_inter.mp he).1
    refine le_trans ?_ (missed_once (k e) (k d) hk).le
    refine sum_le_sum fun i _ => ?_
    by_cases ht : missing i e
    · have h₁ := ht e rfl
      have h₂ := ht d hd
      simp only [X,color,mem_filter,mem_univ,true_and,cut] at h₁ h₂
      simp [ht,h₁,h₂]
    simp [ht]
  exact (sum_le_sum hstep).trans (by simp)

omit [Fintype V] in
theorem OtherColor.twice {A B : Finset E} (h : OtherColor g k A)
    (h' : OtherColor g k B) (ha : Connected g A) (hb : Connected g B)
    (hd : Disjoint A B) (hz : Disjoint (A ∪ B) Z) (P : Finset E) :
    2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P) ≤ (P \ Z).card := by
  have hu : Disjoint (A ∩ P) (B ∩ P) := hd.mono inter_subset_left inter_subset_left
  rw [two_mul]
  refine (Nat.add_le_add (h.rank ha P) (h'.rank hb P)).trans ?_
  rw [← card_union_of_disjoint hu,← union_inter_distrib_right]
  exact card_le_card fun _ he =>
    mem_sdiff.mpr ⟨(mem_inter.mp he).2,disjoint_left.mp hz (mem_inter.mp he).1⟩

#print axioms OtherColor.twice

end
end RailBridge.SixBlock
