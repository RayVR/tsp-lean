import TerminalSearch.Expansion
import ManyPairs.VertexWalk
import RegularGraphPoint

/-!
# One tour for all prices in a neighborhood of the paid subgraph
-/

namespace RailBridge.Paired
open Finset Uniform PairRank
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {Q T D P B U₀ : Finset E} {U W : Finset V} {b c : ℕ}

open FractionalCuts TSPRealTours

/-- The sets of deleted edges and double edges are disjoint.
Thus the absolute error of each internal price occurs at most once. -/
private theorem delete_cost {Z R A : Finset E} {k a : ℕ}
    (hz : Z ⊆ A) (hr : R ⊆ Z) (h : 4 * k + 4 + 6 * R.card ≤ 3 * Z.card + a)
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    3 * ((∑ e ∈ Zᶜ, w e) + 2 * ∑ e ∈ R, w e) + (4 * k + 4) * b ≤
      3 * (∑ e, w e) + 3 * (∑ e ∈ A, |w e - b|) + a * b := by
  have hc : (4 * (k : ℝ) + 4 + 6 * R.card) * b ≤ (3 * (Z.card : ℝ) + a) * b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hb
  have he : (∑ e ∈ Z, (b - w e + 2 * (if e ∈ R then w e - b else 0))) ≤
      ∑ e ∈ A, |w e - b| := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hz (fun i _ _ => abs_nonneg (w i - b)))
    apply sum_le_sum
    intro i _
    split
    · linarith only [le_abs_self (w i - b)]
    linarith only [neg_le_abs (w i - b)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hr,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  linarith only [he,hc,sum_add_sum_compl Z w]

/-- The number of vertices outside S and the number of free components
can both be arbitrary. -/
theorem terminal_vertex_walk (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hn : S.Nonempty) (hf : S ≠ univ) :
    ∃ m : E → ℕ, Connected g (univ.filter fun e => 0 < m e) ∧
      (∀ v, Even (∑ e ∈ star g v, m e)) ∧
      3 * (∑ v ∈ S, ∑ e ∈ star g v, m e) + 8 ≤ 4 * S.card + 2 * paidCharge g S := by
  obtain ⟨Z,R,hz,hr,he,hconn,hb⟩ := expand_terminal_walk hg hl S hn hf
  let p (i : V) : ℝ := if i ∈ S then 1 else 0
  let w (e : E) := p (g e).1 + p (g e).2
  have hcost := delete_cost hz hr hb w (show (0 : ℝ) ≤ 2 by norm_num)
  have hzero : (∑ e ∈ inside g S, |w e - 2|) = 0 := by
    apply sum_eq_zero
    intro e h
    obtain ⟨hu,hv⟩ := mem_inside.mp h
    norm_num [w,p,hu,hv]
  have htot : (∑ e, w e) = 4 * (S.card : ℝ) := binary_price_total hg hl S
  obtain ⟨m,hm,heven,hmult⟩ := walk_multiplicities (even_compl_of_even hg he) hconn
  refine ⟨m,hm,heven,?_⟩
  rw [← hmult w,htot,hzero] at hcost
  unfold w at hcost
  rw [price_visits hl m p] at hcost
  simp only [p,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at hcost
  have h : 3 * (∑ v ∈ S, ((∑ e ∈ star g v, m e : ℕ) : ℝ)) + 8 ≤
      4 * S.card + 2 * paidCharge g S := by
    linarith only [hcost]
  exact_mod_cast h

#print axioms terminal_vertex_walk

/-- A single tour works for all metrics that meet the total price bound.
The exterior prices enter the test only through their sum. -/
theorem terminal_price_tour [Nontrivial V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hn : S.Nonempty) (hf : S ≠ univ) (o : V) :
    ∃ l, IsTour o l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ b t : ℝ, 0 ≤ b →
      (∑ e, c (g e).1 (g e).2) + 3 * (∑ e ∈ inside g S, |c (g e).1 (g e).2 - b|) + t ≤
        (4 * S.card + 4) * b - paidCharge g S * b →
      3 * pathCost c o l o + t ≤ 4 * objective c (graphPoint 4 g) := by
  obtain ⟨Z,R,hz,hr,he,hconn,hb⟩ := expand_terminal_walk hg hl S hn hf
  obtain ⟨l,ht,hcost⟩ := parity_completion_tour o (even_compl_of_even hg he) hconn
  refine ⟨l,ht,?_⟩
  intro c cs cz ct b t hb' hsum
  have h := delete_cost hz hr hb (fun e => c (g e).1 (g e).2) hb'
  rw [graphPoint_cost 4 g c cs]
  push_cast
  linarith only [h,hsum,hcost c cs cz ct]

#print axioms terminal_price_tour

end
end RailBridge.Paired
