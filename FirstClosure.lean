import RoundedDual
import StrictDual

/-!
# A geometric description of the first Chvátal–Gomory closure

Integer objectives give the same constraints as the floors
of row combinations. For each positive denominator, the test
uses one rooted laminar family at a time.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem first_iff_denominators (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) :
    FirstClosure x ↔ ∀ k : ℕ, 0 < k → Denominator k x := by
  refine ⟨fun hc _ hk => hc.denominator hk,fun hd => ⟨hx,?_⟩⟩
  intro c B hs h
  have hu (z : V × V → ℝ) (hz : ∀ e, 0 ≤ z e)
      (hr : ∀ i, ∑ e, rowEntry i e * z e ≤ rowLimit i) :
      ∑ e, (c e.1 e.2 : ℝ) * z e < B := by
    rw [← edgeMass_cost (fun a b => (c a b : ℝ)) (fun a b => by simp only [hs a b])]
    exact h _ ((rows_iff hn hz).mp hr)
  obtain ⟨k,y,hk,he,ht⟩ := strict_dual rowEntry rowLimit (fun e => (c e.1 e.2 : ℝ))
    (B : ℝ) (rows_point hx hn) rows_bounded hu
  exact rounded_dual hx hn c B k y hk (hd k hk) he ht

/-- Each vertex is a possible root. Repetitions specify integer split lengths. -/
theorem first_iff_trees (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V) (r : V) :
    FirstClosure x ↔ ∀ k : ℕ, 0 < k → ∀ M : Multiset (Finset V),
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) →
      (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      (∀ a b, Even (lengthSum M a b)) →
      ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x := by
  rw [first_iff_denominators hx hn]
  exact forall_congr' fun _ => forall_congr' fun hk => denominator_iff_laminar hx hn hk r

#print axioms first_iff_denominators
#print axioms first_iff_trees
end
end HalfCuts
