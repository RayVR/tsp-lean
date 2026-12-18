import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Tactic

open Finset SimpleGraph

namespace HalfCuts

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Separated nonempty groups belong to different components of their induced graph. -/
theorem graph_group_component_count (G : SimpleGraph V)
    {J : Type} [Fintype J] [DecidableEq J]
    (A : J → Finset V) (hne : ∀ j, (A j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, ¬ G.Adj a b) :
    Fintype.card J ≤
      Nat.card (G.induce (↑(univ.biUnion A) : Set V)).ConnectedComponent := by
  classical
  let W : Finset V := univ.biUnion A
  let X : Set V := ↑W
  let H : SimpleGraph X := G.induce X
  let rep : J → V := fun j ↦ Classical.choose (hne j)
  have hrep (j : J) : rep j ∈ A j := Classical.choose_spec (hne j)
  have hrepX (j : J) : rep j ∈ X := by
    change rep j ∈ W
    exact mem_biUnion.mpr ⟨j, mem_univ j, hrep j⟩
  let vertex (j : J) : X := ⟨rep j, hrepX j⟩
  let component (j : J) : H.ConnectedComponent := H.connectedComponentMk (vertex j)
  have hadj_closed (i : J) {u v : X} (hu : u.1 ∈ A i) (huv : H.Adj u v) :
      v.1 ∈ A i := by
    have hvW : v.1 ∈ W := by
      exact v.2
    obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hvW
    by_cases hvi : v.1 ∈ A i
    · exact hvi
    · exfalso
      have hij : i ≠ j := by
        intro hij
        subst j
        exact hvi hvj
      have hG : G.Adj u.1 v.1 := huv
      exact hsep i j hij u.1 hu v.1 hvj hG
  have hwalk_closed (i : J) {u v : X} (hu : u.1 ∈ A i) (p : H.Walk u v) :
      v.1 ∈ A i := by
    induction p with
    | nil => exact hu
    | @cons x y z hxy p ih =>
        exact ih (hadj_closed i hu hxy)
  have hcomponent_injective : Function.Injective component := by
    intro i j hij
    have hreach : H.Reachable (vertex i) (vertex j) :=
      SimpleGraph.ConnectedComponent.exact hij
    have hjin : rep j ∈ A i := hreach.elim fun p ↦ hwalk_closed i (hrep i) p
    by_cases heq : i = j
    · exact heq
    · exfalso
      exact (Finset.disjoint_left.mp (hdisj i j heq)) hjin (hrep j)
  simpa [H, X, W] using Finite.card_le_of_injective component hcomponent_injective

/-- A component deletion bound also bounds each family of separated vertex groups. -/
theorem graph_group_bound (G : SimpleGraph V)
    (hcut : ∀ S : Finset V,
      2 * (Nat.card (G.induce (↑(univ \ S) : Set V)).ConnectedComponent - 1) ≤ S.card)
    {J : Type} [Fintype J] [DecidableEq J]
    (A : J → Finset V) (hne : ∀ j, (A j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, ¬ G.Adj a b) :
    2 * (Fintype.card J - 1) ≤ Fintype.card V - ∑ j, (A j).card := by
  classical
  let W : Finset V := univ.biUnion A
  let S : Finset V := univ \ W
  have hWS : univ \ S = W := by
    ext v
    simp [S]
  have hJcomp := graph_group_component_count G A hne hdisj hsep
  change Fintype.card J ≤
    Nat.card (G.induce (↑W : Set V)).ConnectedComponent at hJcomp
  have hgroups :
      2 * (Fintype.card J - 1) ≤
        2 * (Nat.card (G.induce (↑W : Set V)).ConnectedComponent - 1) := by
    omega
  have hS := hcut S
  rw [hWS] at hS
  have hp : ((univ : Finset J) : Set J).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact hdisj i j hij
  have hWcard : W.card = ∑ j, (A j).card := by
    simpa [W] using Finset.card_biUnion hp
  have hScard : S.card = Fintype.card V - W.card := by
    change (univ \ W).card = Fintype.card V - W.card
    rw [Finset.card_sdiff (subset_univ W), card_univ]
  rw [hScard, hWcard] at hS
  exact hgroups.trans hS

end HalfCuts
