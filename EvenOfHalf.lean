import RankOneCuts

/-!
# Handle parity from singleton splits

Two more singleton splits add one to the half distance
of each incident edge. The degree equations cancel this
increase. Each vertex has a choice of parity.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem even_of_half (hx : Feasible x) (hn : 3 ≤ Fintype.card V)
    (L : Multiset (Finset V)) (H : V → ℕ)
    (hl : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ) (he : ∀ a b, Even (lengthSum L a b))
    (ho : Odd L.card) :
    (L.card : ℝ) + 1 ≤ objective (rounded (halfDist L) H) x := by
  obtain ⟨M,hm,hlen,hcard⟩ := add_singletons hn L hl (fun a => 2 * H a)
  have hme (a b : V) : Even (lengthSum M a b) := by
    by_cases hab : a = b
    · simp [hab,lengthSum,across]
    rw [hlen a b hab,Nat.even_iff]
    have h := Nat.even_iff.mp (he a b)
    omega
  have hb : ((M.card ⌈/⌉ 2 : ℕ) : ℝ) ≤ objective (treePrice M 2) x :=
    tree_of_round hx.1 hn (by decide) ((rounded_iff hx.1).mp hx) M hm hme
  have htotal : 2 * ((M.card ⌈/⌉ 2 : ℕ) : ℝ) = (L.card : ℝ) + 1 + 2 * ∑ v, (H v : ℝ) := by
    rw [← mul_sum] at hcard
    rw [Nat.odd_iff] at ho
    norm_cast
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hobj : 2 * objective (treePrice M 2) x =
      objective (rounded (halfDist L) H) x + 2 * ∑ v, (H v : ℝ) := by
    rw [← objective_ends hx.1 H,← objective_add,← objective_mul]
    unfold objective
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab,hx.1.diag_zero]
    congr 1
    simp only [treePrice,rounded,halfDist,hlen a b hab,Nat.ceilDiv_eq_add_pred_div]
    norm_cast
    omega
  linarith

#print axioms even_of_half
end
end HalfCuts
