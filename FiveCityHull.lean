import TripleFactors
import FactorPrice
import TourCertificate
import TourPermutation
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# The tour hull on five cities

Each simple two-factor on five vertices is one Hamiltonian cycle.
Thus each five-city symmetric triple projection belongs to the tour hull.
-/

namespace FractionalCuts

open Finset TSPRealTours TourHull FactorGadget SimpleGraph

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def factorGraph (y : V → V → ℝ) : SimpleGraph V where
  Adj a b := a ≠ b ∧ y a b = 1 ∧ y b a = 1
  symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := fun _ h => h.1 rfl

omit [DecidableEq V] in
private theorem factorGraph_adj {y : V → V → ℝ} (hy : FactorGadget.TwoFactor y) (a b : V) :
    (factorGraph y).Adj a b ↔ y a b = 1 := by
  constructor
  · exact fun h => h.2.1
  intro h
  refine ⟨?_, h, ?_⟩
  · intro hab
    subst b
    rw [hy.diag] at h
    norm_num at h
  · rw [hy.symm]
    exact h

omit [DecidableEq V] in
private theorem factorGraph_isCycles {y : V → V → ℝ} (hy : FactorGadget.TwoFactor y) :
    (factorGraph y).IsCycles := by
  intro a _
  letI : Fintype ((factorGraph y).neighborSet a) := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card']
  have hfinset : ((factorGraph y).neighborSet a).toFinset =
      univ.filter fun b => y a b = 1 := by
    ext b
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet, factorGraph_adj hy, mem_filter]
    simp
  rw [hfinset]
  have hsum : (∑ b, y a b) = ((univ.filter fun b => y a b = 1).card : ℝ) := by
    calc
      ∑ b, y a b = ∑ b, if y a b = 1 then 1 else 0 := by
        apply sum_congr rfl
        intro b _
        rcases hy.entries a b with h | h <;> simp [h]
      _ = ((univ.filter fun b => y a b = 1).card : ℝ) := by
        rw [card_filter, Nat.cast_sum]
        simp
  rw [hy.row] at hsum
  exact_mod_cast hsum.symm

omit [DecidableEq V] in
private theorem twoFactor_nonneg {y : V → V → ℝ} (hy : FactorGadget.TwoFactor y)
    (a b : V) : 0 ≤ y a b := by
  rcases hy.entries a b with h | h <;> simp [h]

private theorem neighbor_subset_of_cut_zero {y : V → V → ℝ}
    (hy : FactorGadget.TwoFactor y) (S : Finset V) (hcut : cutWeight y S = 0)
    {a : V} (ha : a ∈ S) : (factorGraph y).neighborSet a ⊆ ↑(S.erase a) := by
  intro b hb
  have hab : y a b = 1 := (factorGraph_adj hy a b).mp hb
  have hba : b ∈ S := by
    by_contra hnot
    have hbc : b ∈ Sᶜ := by simpa
    have hinner : y a b ≤ ∑ v ∈ Sᶜ, y a v :=
      single_le_sum (fun v _ => twoFactor_nonneg hy a v) hbc
    have houter : (∑ v ∈ Sᶜ, y a v) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, y u v :=
      single_le_sum (fun u _ => sum_nonneg fun v _ => twoFactor_nonneg hy u v) ha
    unfold cutWeight crossWeight at hcut
    linarith
  exact Set.mem_setOf_eq.mpr (mem_erase.mpr ⟨hb.1.symm, hba⟩)

private theorem three_le_card_of_cut_zero {y : V → V → ℝ}
    (hy : FactorGadget.TwoFactor y) (S : Finset V) (hcut : cutWeight y S = 0)
    (hS : S.Nonempty) : 3 ≤ S.card := by
  obtain ⟨a, ha⟩ := hS
  have hsub := neighbor_subset_of_cut_zero hy S hcut ha
  have hcard := Set.ncard_le_ncard hsub
  have hne : ((factorGraph y).neighborSet a).Nonempty := by
    by_contra h
    have hone : ∀ b, y a b ≠ 1 := by
      intro b hb
      exact h ⟨b, (factorGraph_adj hy a b).mpr hb⟩
    have hzero : ∀ b, y a b = 0 := by
      intro b
      exact (hy.entries a b).resolve_right (hone b)
    have hrow := hy.row a
    rw [sum_eq_zero fun b _ => hzero b] at hrow
    norm_num at hrow
  have htwo := factorGraph_isCycles hy hne
  rw [htwo] at hcard
  change 2 ≤ (↑(S.erase a) : Set V).ncard at hcard
  rw [Set.ncard_coe_Finset] at hcard
  have hcard' : 2 ≤ (S.erase a).card := hcard
  rw [card_erase_of_mem ha] at hcard'
  omega

theorem TwoFactor.subtourFeasible_of_card_five {y : V → V → ℝ}
    (hy : FactorGadget.TwoFactor y) (hn : Fintype.card V = 5) : SubtourFeasible y := by
  refine ⟨hy.symm, hy.diag, twoFactor_nonneg hy, ?_, ?_⟩
  · intro a
    unfold degree cutWeight crossWeight
    rw [show ({a} : Finset V)ᶜ = univ.erase a by ext; simp [eq_comm]]
    simp only [sum_singleton]
    have h := sum_erase_add univ (fun b => y a b) (mem_univ a)
    change (∑ b ∈ univ.erase a, y a b) + y a a = ∑ b, y a b at h
    rw [hy.diag, add_zero, hy.row] at h
    exact h
  intro S hS hp
  obtain ⟨n, hncut⟩ := hy.cut_even S
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by
    intro hnzero
    rw [hnzero] at hncut
    norm_num at hncut
    have hleft := three_le_card_of_cut_zero hy S hncut hS
    have hright := three_le_card_of_cut_zero hy Sᶜ (by
      rw [cutWeight_compl hy.symm]
      exact hncut) (by
        rw [nonempty_iff_ne_empty]
        simpa using hp)
    have hsum := card_add_card_compl S
    rw [hn] at hsum
    omega)
  rw [hncut]
  exact_mod_cast (show 2 ≤ 2 * n by omega)

private theorem factorGraph_connected {y : V → V → ℝ}
    (hy : FactorGadget.TwoFactor y) (hn : Fintype.card V = 5) : (factorGraph y).Connected := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine SimpleGraph.Connected.mk ?_
  intro a b
  by_contra hab
  let S : Finset V := univ.filter fun x => (factorGraph y).Reachable a x
  have ha : a ∈ S := by simp [S, SimpleGraph.Reachable.refl]
  have hb : b ∉ S := by simpa [S] using hab
  have hproper : S ≠ univ := by
    intro h
    have : b ∈ S := by rw [h]; simp
    exact hb this
  have hcut : cutWeight y S = 0 := by
    unfold cutWeight crossWeight
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    rcases hy.entries u v with hzero | hone
    · exact hzero
    exfalso
    have hadj : (factorGraph y).Adj u v := (factorGraph_adj hy u v).mpr hone
    have hur : (factorGraph y).Reachable a u := (mem_filter.mp hu).2
    have hvr : (factorGraph y).Reachable a v := hur.trans hadj.reachable
    have hvS : v ∈ S := mem_filter.mpr ⟨mem_univ _, hvr⟩
    have hvnot : v ∉ S := by simpa using hv
    exact hvnot hvS
  have hsub := (FractionalCuts.TwoFactor.subtourFeasible_of_card_five hy hn).subtour
    S ⟨a, ha⟩ hproper
  rw [hcut] at hsub
  norm_num at hsub

omit [Fintype V] [DecidableEq V] in
private theorem tour_of_spanning_cycle {G : SimpleGraph V} {r : V} (p : G.Walk r r)
    (hp : p.IsCycle) (hv : p.toSubgraph.verts = Set.univ) :
    ∃ l : List V, IsTour r l ∧
      SelectedCutTours.arcs r l r = p.darts.map fun d => (d.fst, d.snd) := by
  let l := p.support.tail.dropLast
  have htne : p.support.tail ≠ [] := by
    intro h
    have hs : p.support = [r] := by rw [p.support_eq_cons, h]
    have hlen := p.length_support
    rw [hs] at hlen
    have hp3 := hp.three_le_length
    simp only [List.length_singleton] at hlen
    omega
  have htail : p.support.tail = l ++ [r] := by
    have hlast : p.support.tail.getLast htne = r := by
      rw [List.getLast_tail]
      exact p.getLast_support
    dsimp [l]
    calc
      p.support.tail =
          p.support.tail.dropLast ++ [p.support.tail.getLast htne] :=
        (List.dropLast_append_getLast htne).symm
      _ = p.support.tail.dropLast ++ [r] := by rw [hlast]
  have hfirst : p.support.dropLast = r :: l := by
    rw [p.support_eq_cons, List.dropLast_cons_of_ne_nil htne]
  have htnd : p.support.tail.Nodup := hp.support_nodup
  have hnodup : l.Nodup := by
    rw [htail, List.nodup_append] at htnd
    exact htnd.1
  have hrnot : r ∉ l := by
    rw [htail, List.nodup_append] at htnd
    exact List.disjoint_singleton.mp htnd.2.2
  have hcover (v : V) : v = r ∨ v ∈ l := by
    have hvs : v ∈ p.support := by
      rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv]
      exact Set.mem_univ v
    rw [p.support_eq_cons, htail, List.mem_cons, List.mem_append,
      List.mem_singleton] at hvs
    tauto
  refine ⟨l, ⟨hnodup, hrnot, hcover⟩, ?_⟩
  simp only [SelectedCutTours.arcs]
  rw [← hfirst, ← htail, ← p.map_fst_darts, ← p.map_snd_darts]
  simpa [List.unzip_eq_map, Function.comp_def] using
    (List.zip_unzip (p.darts.map fun d => (d.fst, d.snd)))

private theorem graph_count (P : Equiv.Perm V) {r : V} {l : List V} (ht : IsTour r l)
    (hg : (SelectedCutTours.arcs r l r).toFinset =
      univ.image fun u => (u, P u)) (i j : V) :
    TourCertificate.pathEdgeCount i j r l r =
      (if P i = j then 1 else 0) + (if P j = i then 1 else 0) := by
  apply Nat.cast_injective (R := ℝ)
  rw [TourCertificate.pathEdgeCount_cast,
    ← TourDecomposition.sum_arcs_eq_pathCost _ r l ht, hg,
    sum_image (fun _ _ _ _ he => congrArg Prod.fst he)]
  simp [edgeInd, TourCertificate.edgeUse, ite_and, sum_add_distrib]

theorem TwoFactor.mem_points_of_card_five {y : V → V → ℝ}
    (hy : FactorGadget.TwoFactor y) (hn : Fintype.card V = 5) (r : V) :
    y ∈ TourHull.points r := by
  classical
  let G := factorGraph y
  have hcycles : G.IsCycles := factorGraph_isCycles hy
  have hconn : G.Connected := factorGraph_connected hy hn
  let c : G.ConnectedComponent := G.connectedComponentMk r
  have hcsupp : c.supp = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    exact (c.mem_supp_iff v).mpr (by
      change G.connectedComponentMk v = G.connectedComponentMk r
      exact ConnectedComponent.sound (hconn v r))
  have hnr : (G.neighborSet r).Nonempty := by
    by_contra h
    have hone : ∀ b, y r b ≠ 1 := by
      intro b hb
      exact h ⟨b, (factorGraph_adj hy r b).mpr hb⟩
    have hzero : ∀ b, y r b = 0 := by
      intro b
      exact (hy.entries r b).resolve_right (hone b)
    have hrow := hy.row r
    rw [sum_eq_zero fun b _ => hzero b] at hrow
    norm_num at hrow
  obtain ⟨p, hp, hpverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) (v := r) (by simp [c]) hnr
  have hpverts' : p.toSubgraph.verts = Set.univ := hpverts.trans hcsupp
  obtain ⟨l, ht, harcs⟩ := tour_of_spanning_cycle p hp hpverts'
  obtain ⟨P, hParcs, _, _⟩ := TourDecomposition.exists_perm_of_isTour r l ht
  have hg : (SelectedCutTours.arcs r l r).toFinset =
      univ.image fun u => (u, P u) := by
    ext ⟨u, v⟩
    simp [hParcs]
  have hadj (i j : V) : G.Adj i j ↔ P i = j ∨ P j = i := by
    have hi : i ∈ p.toSubgraph.verts := hpverts'.symm ▸ Set.mem_univ i
    rw [← hp.adj_toSubgraph_iff_of_isCycles hcycles hi j]
    rw [← p.toSubgraph.mem_edgeSet, p.mem_edges_toSubgraph]
    simp only [SimpleGraph.Walk.edges, List.mem_map]
    constructor
    · rintro ⟨d, hd, he⟩
      have hor : d.toProd = (i, j) ∨ d.toProd = (j, i) := by
        simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using he
      rcases hor with h | h
      · left
        apply (hParcs i j).mp
        rw [harcs]
        exact List.mem_map.mpr ⟨d, hd, h⟩
      · right
        apply (hParcs j i).mp
        rw [harcs]
        exact List.mem_map.mpr ⟨d, hd, h⟩
    · rintro (h | h)
      · have hm := (hParcs i j).mpr h
        rw [harcs] at hm
        obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
        refine ⟨d, hd, ?_⟩
        simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using Or.inl he
      · have hm := (hParcs j i).mpr h
        rw [harcs] at hm
        obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
        refine ⟨d, hd, ?_⟩
        simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using Or.inr he
  have heq : TourCertificate.tourEdge r l = y := by
    funext i j
    rw [TourCertificate.tourEdge_eq_count, graph_count P ht hg i j]
    have h01 := (TourCertificate.tourEdge_mem_points (by omega) ht).2.1 i j
    rw [TourCertificate.tourEdge_eq_count, graph_count P ht hg i j] at h01
    by_cases h : G.Adj i j
    · have hpos : 0 < (if P i = j then 1 else 0) + (if P j = i then 1 else 0) := by
        rcases (hadj i j).mp h with h | h <;> simp [h]
      have hone : (if P i = j then 1 else 0) + (if P j = i then 1 else 0) = 1 := by
        rcases h01 with hzero | hone
        · have hz : (if P i = j then 1 else 0) + (if P j = i then 1 else 0) = 0 :=
            Nat.cast_eq_zero.mp hzero
          omega
        · exact Nat.cast_eq_one.mp hone
      rw [hone, (factorGraph_adj hy i j).mp h]
      norm_num
    · have hP : P i ≠ j ∧ P j ≠ i := not_or.mp (mt (hadj i j).mpr h)
      have hyzero : y i j = 0 :=
        (hy.entries i j).resolve_right (fun hone => h ((factorGraph_adj hy i j).mpr hone))
      simp [hP.1, hP.2, hyzero]
  rw [← heq]
  exact TourCertificate.tourEdge_mem_points (by omega) ht

theorem TripleWeights.five_city_tour_hull {U : V → V → V → ℝ}
    (hu : TripleWeights U) (hn : Fintype.card V = 5) (r : V) :
    used U ∈ convexHull ℝ (TourHull.points r) := by
  apply convexHull_mono (fun y hy => TwoFactor.mem_points_of_card_five hy hn r)
  exact hu.two_factors (by omega)

#print axioms TwoFactor.subtourFeasible_of_card_five
#print axioms TwoFactor.mem_points_of_card_five
#print axioms TripleWeights.five_city_tour_hull

end

end FractionalCuts
