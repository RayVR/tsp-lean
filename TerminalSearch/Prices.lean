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
private theorem delete_cost {Z R A : Finset E} {k : ℕ}
    (hz : Z ⊆ A) (hr : R ⊆ Z) (h : 2 * k + 4 + 6 * R.card ≤ 3 * Z.card)
    (w : E → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    3 * ((∑ e ∈ Zᶜ, w e) + 2 * ∑ e ∈ R, w e) + (2 * k + 4) * b ≤
      3 * (∑ e, w e) + 3 * ∑ e ∈ A, |w e - b| := by
  have hc : (2 * (k : ℝ) + 4 + 6 * R.card) * b ≤ 3 * (Z.card : ℝ) * b :=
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
    (S : Finset V) (hn : 1 < S.card) (hf : S ≠ univ)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary (paidGraph g S) f)
    (h3 : ∀ f, boundary (paidGraph g S) f = 3 → ∀ v : S,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star (paidGraph g S) v,
        jump (f (paidGraph g S e).1) (f (paidGraph g S e).2)) :
    ∃ m : E → ℕ, Connected g (univ.filter fun e => 0 < m e) ∧
      (∀ v, Even (∑ e ∈ star g v, m e)) ∧
      3 * (∑ v ∈ S, ∑ e ∈ star g v, m e) + 8 ≤ 8 * S.card := by
  obtain ⟨Z,R,hz,hr,he,hconn,hb⟩ := expand_terminal_walk hg hl S hn hf hc h3
  let p (i : V) : ℝ := if i ∈ S then 1 else 0
  let w (e : E) := p (g e).1 + p (g e).2
  have hcost := delete_cost hz hr hb w (show (0 : ℝ) ≤ 2 by norm_num)
  have hzero : (∑ e ∈ inside g S, |w e - 2|) = 0 := by
    apply sum_eq_zero
    intro e h
    obtain ⟨hu,hv⟩ := mem_inside.mp h
    norm_num [w,p,hu,hv]
  have htot : (∑ e, w e) = 4 * (S.card : ℝ) := binary_price_total hg hl S
  obtain ⟨m,hm,heven,hbound⟩ := visits_of_set_price hg hl S (even_compl_of_even hg he)
    hconn (d := 12) (by
      change 3 * ((∑ e ∈ Zᶜ, w e) + 2 * ∑ e ∈ R, w e) + 2 * (12 : ℕ) / 3 ≤ 2 * ∑ e, w e
      push_cast
      linarith only [hcost,hzero,htot])
  exact ⟨m,hm,heven,by omega⟩

#print axioms terminal_vertex_walk

/-- A single tour works for all metrics that meet the total price bound.
The exterior prices enter the test only through their sum. -/
theorem terminal_price_tour [Nontrivial V] (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (S : Finset V) (hn : 1 < S.card) (hf : S ≠ univ)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary (paidGraph g S) f)
    (h3 : ∀ f, boundary (paidGraph g S) f = 3 → ∀ v : S,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star (paidGraph g S) v,
        jump (f (paidGraph g S e).1) (f (paidGraph g S e).2)) (o : V) :
    ∃ l, IsTour o l ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ b t : ℝ, 0 ≤ b →
      (∑ e, c (g e).1 (g e).2) + 3 * (∑ e ∈ inside g S, |c (g e).1 (g e).2 - b|) + t ≤
        (2 * S.card + 4) * b →
      3 * pathCost c o l o + t ≤ 4 * objective c (graphPoint 4 g) := by
  obtain ⟨Z,R,hz,hr,he,hconn,hb⟩ := expand_terminal_walk hg hl S hn hf hc h3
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
