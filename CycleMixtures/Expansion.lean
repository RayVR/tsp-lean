import CycleMixtures.Lengths
import GirthPrice.Growth
import TerminalSearch.Expansion
import LayerExpansion

/-!
# Expansion and girth suffice for the short sides

A cut with at most eight edges has a small side by expansion.
A cyclic component of that side would exceed the size limit by growth.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open Paired TSPRealTours FractionalCuts Layers

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r L K : ℕ}

omit [Fintype V] in
private theorem forest_price (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hG : ∀ A : Finset V, A.Nonempty → A.card < L → (inside g A).card < A.card)
    (hr : 6 + 2*r ≤ L) (S : Finset V)
    (hn : S.Nonempty) (h8 : (border g S).card ≤ 8) (hs : S.card < 4 + 3^r) :
    2 * S.card + 2 ≤ (border g S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hj : Joins g univ S
    · have h4 (v) : (border g {v}).card = 4 := by
        simpa [Paired.star,border] using hg.degree v
      by_cases ha : 5 ≤ S.card
      · have h := large_shore (m := 4) (k := L) (r := r) hl h4
          (fun A _ hh => hG A (card_pos.mp (by omega))) hr hj ha (by omega)
        omega
      have := hG S hn (by omega)
      have := paid_counts hg hl S
      omega
    rw [joins_iff_cut] at hj
    push_neg at hj
    obtain ⟨A,ha,hsub,hd⟩ := hj
    have hz : (across g S A).card = 0 := by
      rw [card_eq_zero]
      exact eq_empty_iff_forall_not_mem.mpr fun e he => disjoint_left.mp hd (mem_univ _) he
    have he : (border g A).card + (border g (S \ A)).card = (border g S).card := by
      rw [border_decomp hsub.1,border_decomp (sdiff_subset : S \ A ⊆ S),
        across_flip,ports_compl hsub.1,hz]
      have := card_le_card (inter_subset_left : border g S ∩ border g A ⊆ border g S)
      omega
    have ht : S \ A ⊂ S := by
      obtain ⟨v,hv⟩ := ha
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hsub.1 hv))).2 hv⟩
    have h1 := ih A hsub ha (by omega) ((card_le_card hsub.1).trans_lt hs)
    have h2 := ih (S \ A) ht (sdiff_nonempty.mpr hsub.2) (by omega)
      ((card_le_card ht.1).trans_lt hs)
    have := card_sdiff_add_card_eq_card hsub.1
    omega

omit [DecidableEq E] in
private theorem small_side (hK : Expands g K) (S : Finset V) :
    min S.card (univ \ S).card ≤ K * (border g S).card := by
  rw [card_border_boundary]
  obtain ⟨b,h⟩ := hK (fun v => decide (v ∈ S))
  cases b
  · refine (min_le_left _ _).trans ?_
    simpa [jump] using h
  · refine (min_le_right _ _).trans ?_
    simpa [jump,show univ \ S = univ.filter (fun v => v ∉ S) by ext; simp,card_filter] using h

theorem short_sides_of_expansion {t : ℝ} (ht : 4 ≤ t) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hK : Expands g K)
    (hG : ∀ A : Finset V, A.Nonempty → A.card < L → (inside g A).card < A.card)
    (hr : 6 + 2*r ≤ L) (hs : 8*K < 4 + 3^r) : ShortSides g t := by
  intro S s
  have hlow (h8 : (border g S).card ≤ 8) (hpos : 0 < (border g S).card) :
      2*s+2 ≤ ((border g S).card : ℝ) := by
    have ht := (small_side hK S).trans
      (by simpa [mul_comm] using (Nat.mul_le_mul_left K h8) :
        K * (border g S).card ≤ 8*K)
    have hf (A : Finset V) (ha : A.card = min S.card (univ \ S).card)
        (he : border g A = border g S) :
        2 * A.card + 2 ≤ (border g S).card := by
      have hn : A.Nonempty := by
        by_contra! h
        rw [← he,not_nonempty_iff_eq_empty.mp h] at hpos
        simp [border] at hpos
      rw [← he] at h8 ⊢
      exact forest_price hg hl hG hr A hn h8 (ha.trans_lt (ht.trans_lt hs))
    have h : 2 * min S.card (univ \ S).card + 2 ≤ (border g S).card := by
      rcases le_total S.card (univ \ S).card with h|h
      · simpa only [min_eq_left h] using hf S (min_eq_left h).symm rfl
      · simpa only [min_eq_right h] using hf (univ \ S) (min_eq_right h).symm (compl_border S)
    dsimp only [s]
    exact_mod_cast h
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;>
    have hcut := hlow (by omega) (by omega) <;> rw [h] at hcut <;> norm_num at hcut <;> linarith

/-- Use any expansion parameter. Girth sets the allowable range of parameters. -/
theorem expander_tours [Nontrivial V] (o : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hK : Expands g K)
    (hG : ∀ A : Finset V, A.Nonempty → A.card < L → (inside g A).card < A.card)
    (hr : 6 + 2*r ≤ L) (hs : 8*K < 4 + 3^r) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (67*(L:ℝ)-82)/(51*(L:ℝ)-80) * objective c (graphPoint 4 g) := by
  have ht : (4:ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  exact girth_tours o hg hl (short_sides_of_expansion ht hg hl hK hG hr hs)
    (by exact_mod_cast (show 3 ≤ L by omega))
    (fun A hn ha => hG A hn (by exact_mod_cast ha))

#print axioms expander_tours

/-- At girth twelve the exit count gives a strict margin for expansion parameter three. -/
theorem expander_exit_tours [Nontrivial V] (o : V) (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hK : Expands g K)
    (hG : ∀ A : Finset V, A.Nonempty → A.card < L → (inside g A).card < A.card)
    (hL : 10 ≤ L) (hr : 6 + 2*r ≤ L) (hs : 8*K < 4 + 3^r) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (67*(L:ℝ)-202)/(51*(L:ℝ)-160) * objective c (graphPoint 4 g) := by
  have hp : (10:ℝ) ≤ L := by exact_mod_cast hL
  exact girth_exit_tours o hg hl (short_sides_of_expansion
    (by linarith : 4 ≤ (L:ℝ) - 5/2) hg hl hK hG hr hs) hp
    (fun A hn ha => hG A hn (by exact_mod_cast ha))

#print axioms expander_exit_tours

end
end RailBridge.CycleMixture
