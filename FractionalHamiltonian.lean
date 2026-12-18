import GraphGroups
import SupportCycles
import HalfRounding
import TourMoments

namespace HalfCuts

open Finset FractionalCuts SimpleGraph
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A graph separator bound gives a fractional Hamiltonian cycle in the graph. -/
theorem fractional_hamiltonian (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hcut : ∀ S : Finset V,
      2 * (Nat.card (G.induce (↑(univ \ S) : Set V)).ConnectedComponent - 1) ≤ S.card) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ a b, ¬ G.Adj a b → x a b = 0) ∧
      (∀ a b, x a b ≤ 1) ∧
      objective (fun _ _ ↦ 1) x = Fintype.card V := by
  classical
  let f : V → V → ℕ := fun a b ↦ if G.Adj a b then 0 else 1
  have hsym (a b : V) : f a b = f b a := by
    simp only [f, G.adj_comm]
  have hsep (J : Type) [Fintype J] (hJ : 2 ≤ Fintype.card J)
      (A : J → Finset V) (hne : ∀ j, (A j).Nonempty)
      (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
      (hcost : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 0 < f a b) :
      2 * (Fintype.card J - 1) ≤ Fintype.card V - ∑ j, (A j).card := by
    letI : DecidableEq J := Classical.decEq J
    apply graph_group_bound G hcut A hne hdisj
    intro i j hij a ha b hb hab
    have hf := hcost i j hij a ha b hb
    simp [f, hab] at hf
  obtain ⟨x, hx, _, hzero⟩ := separator_cycle hn f hsym hsep
  have hsupp (a b : V) (hab : ¬ G.Adj a b) : x a b = 0 := by
    apply hzero a b
    simp [f, hab]
  have hbox (a b : V) : x a b ≤ 1 := by
    by_cases hab : a = b
    · subst b
      simp [hx.diag_zero]
    · have hpair : ({a, b} : Finset V) ≠ univ := by
        intro heq
        have hcard := congrArg Finset.card heq
        simp [hab] at hcard
        omega
      have hpaircut := hx.subtour {a, b} (by simp) hpair
      rw [TourMoments.cut_pair hx hab] at hpaircut
      linarith
  refine ⟨x, hx, hsupp, hbox, ?_⟩
  simpa using objective_const hx 1

end
end HalfCuts
