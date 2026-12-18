import EndCycle
import GraphGroups

/-!
# Fractional Hamiltonian paths in tough graphs

The component bound supplies a fractional path between each pair of distinct vertices.
The path with its closing edge gives a subtour-feasible point.
-/

namespace HalfCuts

open Finset FractionalCuts SimpleGraph
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A two-tough graph has a supported fractional Hamiltonian path with specified ends. -/
theorem fractional_hamiltonian_path (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hcut : ∀ S : Finset V,
      2 ≤ Nat.card (G.induce (↑(univ \ S) : Set V)).ConnectedComponent →
      2 * Nat.card (G.induce (↑(univ \ S) : Set V)).ConnectedComponent ≤ S.card)
    {a b : V} (hab : a ≠ b) :
    ∃ x : V → V → ℝ,
      (∀ i j, x i j = x j i) ∧
      (∀ i, x i i = 0) ∧
      (∀ i j, 0 ≤ x i j) ∧
      (∀ i, ∑ j, x i j = if i = a ∨ i = b then 1 else 2) ∧
      (∀ i j, ¬ G.Adj i j → x i j = 0) ∧
      SubtourFeasible (fun i j ↦ x i j + edgeInd a b i j) := by
  classical
  let f : V → V → ℕ := fun i j ↦ if G.Adj i j then 0 else 1
  have hsym (i j : V) : f i j = f j i := by
    simp only [f, G.adj_comm]
  have hsep (J : Type) [Fintype J] (hJ : 2 ≤ Fintype.card J)
      (A : J → Finset V) (hne : ∀ j, (A j).Nonempty)
      (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
      (hcost : ∀ i j, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, 0 < f u v) :
      2 * Fintype.card J + ∑ j, (A j).card ≤ Fintype.card V := by
    letI : DecidableEq J := Classical.decEq J
    let W : Finset V := univ.biUnion A
    let S : Finset V := univ \ W
    have hWS : univ \ S = W := by
      ext v
      simp [S]
    have hgroups : Fintype.card J ≤
        Nat.card (G.induce (↑W : Set V)).ConnectedComponent := by
      apply graph_group_component_count G A hne hdisj
      intro i j hij u hu v hv huv
      have hp := hcost i j hij u hu v hv
      simp [f, huv] at hp
    have hcomponents : 2 ≤
        Nat.card (G.induce (↑W : Set V)).ConnectedComponent := hJ.trans hgroups
    have hc := hcut S
    rw [hWS] at hc
    have hc' := hc hcomponents
    have hp : ((univ : Finset J) : Set J).PairwiseDisjoint A := by
      intro i _ j _ hij
      exact hdisj i j hij
    have hWcard : W.card = ∑ j, (A j).card := by
      simpa [W] using Finset.card_biUnion hp
    have hScard : S.card = Fintype.card V - W.card := by
      change (univ \ W).card = Fintype.card V - W.card
      rw [Finset.card_sdiff (subset_univ W), card_univ]
    rw [hScard, hWcard] at hc'
    omega
  obtain ⟨z, hz, habz, hsupp⟩ := separator_path hn f hsym hsep hab
  let x : V → V → ℝ := fun i j ↦ z i j - edgeInd a b i j
  have hsymx (i j : V) : x i j = x j i := by
    simp only [x, hz.symm i j, edgeInd_symm]
  have hdiag (i : V) : x i i = 0 := by
    simp [x, hz.diag_zero, edgeInd_diag_zero hab]
  have hnonneg (i j : V) : 0 ≤ x i j :=
    sub_nonneg.mpr (edgeInd_le_of_one hz hab habz i j)
  have hrow (i : V) : ∑ j, x i j = if i = a ∨ i = b then 1 else 2 := by
    simp only [x, sum_sub_distrib, hz.row_sum, sum_edgeInd]
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      simp [hia, hib, hab, Ne.symm hab] <;> norm_num
  have hsuppx (i j : V) (hij : ¬ G.Adj i j) : x i j = 0 := by
    have hf : 0 < f i j := by simp [f, hij]
    exact sub_eq_zero.mpr (hsupp i j hf)
  have haug : (fun i j ↦ x i j + edgeInd a b i j) = z := by
    funext i j
    simp [x]
  refine ⟨x, hsymx, hdiag, hnonneg, hrow, hsuppx, ?_⟩
  rw [haug]
  exact hz

#print axioms fractional_hamiltonian_path

end
end HalfCuts
