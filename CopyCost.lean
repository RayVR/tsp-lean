import CutCopy

/-!
# Integer prices on copies

Give the edge between two copies an integer price.
The loss in the lower bound equals the distance from two times the vertex price to this integer.
-/

namespace OddMatching
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {x : V → V → ℝ}

theorem copy_cost (hx : SubtourFeasible x) (c : V → V → ℕ)
    (hs : ∀ a b, c a b = c b a) (hz : ∀ a, c a a = 0)
    (p : V → ℝ) (S : I → Finset V) (w : I → ℝ)
    (h : ∀ a b, a ≠ b →
      p a + p b + (∑ i, w i * delta (S i) a b) ≤ (c a b : ℝ))
    (v : V) (r : ℕ) :
    ∃ (y : Option V → Option V → ℝ) (d : Option V → Option V → ℕ)
      (q : Option V → ℝ), SubtourFeasible y ∧ (∀ a b, d a b = d b a) ∧
      (∀ a, d a a = 0) ∧ (∀ a, q (some a) = p a) ∧
      (∀ a b, a ≠ b → q a + q b +
        (∑ i, w i * delta (copySet v (S i)) a b) ≤ (d a b : ℝ)) ∧
      2 * (∑ a, q a) = 2 * (∑ a, p a) + r - |2 * p v - r| ∧
      objective (fun a b => (d a b : ℝ)) y =
        objective (fun a b => (c a b : ℝ)) x + r := by
  obtain ⟨y, hy, hedge, hobj, _⟩ := split_vertex hx v
  let q (a : Option V) := a.elim (min (p v) ((r : ℝ) - p v)) p
  let d (a b : Option V) := c (a.getD v) (b.getD v) +
    if a ≠ b ∧ a.getD v = b.getD v then r else 0
  refine ⟨y, d, q, hy, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro a b
    simp only [d, hs (a.getD v) (b.getD v), ne_comm (a := a),
      eq_comm (a := a.getD v) (b := b.getD v)]
  · intro a
    simp [d, hz]
  · intro a b hab
    simp_rw [copySet_delta]
    have hle (a : Option V) : q a ≤ p (a.getD v) := by
      cases a
      · exact min_le_left _ _
      · exact le_rfl
    by_cases he : a.getD v = b.getD v
    · have hq : q a + q b ≤ r := by
        have hmin := min_le_right (p v) ((r : ℝ) - p v)
        cases a <;> cases b <;> simp [q] at he hab ⊢
        all_goals first | contradiction | subst_vars
        all_goals linarith
      simpa [d,hab,he,hz,delta] using hq
    · have hsum := add_le_add (hle a) (hle b)
      simpa [d,he] using (add_le_add hsum le_rfl).trans (h _ _ he)
  · rw [Fintype.sum_option]
    change 2 * (min (p v) ((r : ℝ) - p v) + ∑ a, p a) = _
    rcases le_total (p v) ((r : ℝ) - p v) with hl | hl
    · rw [min_eq_left hl, abs_of_nonpos (by linarith : 2 * p v - r ≤ 0)]
      ring
    rw [min_eq_right hl, abs_of_nonneg (by linarith : 0 ≤ 2 * p v - r)]
    ring
  · let C (a b : V) := (c a b : ℝ)
    have hd : (fun a b => (d a b : ℝ)) = fun a b =>
        C (a.getD v) (b.getD v) + (r : ℝ) * edgeInd none (some v) a b := by
      funext a b
      cases a <;> cases b <;> simp [d, C, edgeInd, eq_comm, mul_ite]
    rw [hd, objective_add, objective_mul, objective_edge_value hy.symm,
      hedge, mul_one, hobj C (by simp [C,hz]) (fun a b => by simp only [C,hs a b])]

#print axioms copy_cost

end
end OddMatching
