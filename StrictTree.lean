import TreeLeaves

/-!
# Positive tree prices

A zero leaf receives 2k singleton splits. The rounded cost gains one
unit on each incident edge. The degree equation preserves the slack.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {k : ℕ} {x : V → V → ℝ}

private theorem leaf_price (hx : SubtourFeasible x) (hk : 0 < k)
    (M N : Multiset (Finset V)) (p : V → ℕ)
    (hl : ∀ a b, a ≠ b → lengthSum N a b = lengthSum M a b + 2*k*p a + 2*k*p b) :
    objective (treePrice N k) x =
      objective (treePrice M k) x + 2 * ∑ a, (p a : ℝ) := by
  have he (a b : V) (hab : a ≠ b) :
      treePrice N k a b = treePrice M k a b + ((p a + p b : ℕ) : ℝ) := by
    have hd : halfDist N a b = halfDist M a b + k * (p a + p b) := by
      unfold halfDist
      rw [hl a b hab,show lengthSum M a b + 2*k*p a + 2*k*p b =
        lengthSum M a b + 2*(k*(p a+p b)) by ring,Nat.add_mul_div_left _ _ (by decide)]
    unfold treePrice
    rw [hd,ceilDiv_add_mul _ _ _ hk,Nat.cast_add]
  rw [← objective_ends hx p,← objective_add]
  unfold objective
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · simp [h,hx.diag_zero]
  rw [he a b h]

/-- Each leaf length is between one and two times the denominator. -/
theorem positive_tree [DecidablePred (large (V := V))]
    (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (hk : 0 < k) (r : V) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ r ∉ S)
    (he : ∀ a b, Even (lengthSum M a b)) (hs : ∀ S, M.count S < 2 * k) :
    ∃ N : Multiset (Finset V), (∀ S ∈ N, S.Nonempty ∧ S ≠ univ) ∧
      (∀ a b, Even (lengthSum N a b)) ∧
      (∀ a b, a ≠ b → 0 < lengthSum N a b ∧
        lengthSum N a b ≤ lengthSum (M.filter large) a b + 4*k) ∧
      (((N.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice N k) x →
        ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x) := by
  let p (v : V) := if M.count (leaf r v) = 0 then 1 else 0
  have hb (v : V) :
      0 < M.count (leaf r v) + 2*k*p v ∧ M.count (leaf r v) + 2*k*p v ≤ 2*k := by
    have := hs (leaf r v)
    unfold p
    split <;> simp only [mul_one,mul_zero] <;> omega
  have hp : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ := fun S hS =>
    ⟨(hm S hS).1,fun h => (hm S hS).2 (h.symm ▸ mem_univ _)⟩
  obtain ⟨N,hN,hl,hc⟩ := add_singletons hn M hp (fun v => 2*k*p v)
  refine ⟨N,hN,?_,?_,?_⟩
  · intro a b
    by_cases hab : a = b
    · simp [hab,lengthSum,across]
    rw [hl a b hab]
    exact ((he a b).add ((even_two.mul_right _).mul_right _)).add
      ((even_two.mul_right _).mul_right _)
  · intro a b hab
    rw [hl a b hab,leaf_lengths hn r M hm a b hab]
    have := hb a
    have := hb b
    omega
  · have hcard : N.card = M.card + k * (2 * ∑ v, p v) := by
      rw [hc,← mul_sum]
      ring
    rw [leaf_price hx hk M N p hl,hcard,ceilDiv_add_mul _ _ _ hk]
    push_cast
    exact fun h => by linarith

#print axioms positive_tree
end
end HalfCuts
