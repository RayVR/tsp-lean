import TripleFactors
import TourPermutation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# A Hamiltonian order from the number of edges

Assume maximum degree two and the forest bound on each proper subset.
With n − 1 or more edges, the graph contains a path through all cities.
-/

namespace FractionalCuts

open Finset SimpleGraph
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph of all edges of weight two thirds. -/
def heavyGraph (U : V → V → V → ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ used U i j = 2 / 3 ∧ used U j i = 2 / 3
  symm := by
    rintro i j ⟨hij, h, h'⟩
    exact ⟨Ne.symm hij, h', h⟩
  loopless := by
    intro i h
    exact h.1 rfl

private theorem connected_of_almost_sparse_graph
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 5 ≤ Fintype.card V)
    (hsparse : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      #(G.edgeFinset ∩ S.sym2) ≤ S.card - 1)
    (hmany : Fintype.card V - 1 ≤ #G.edgeFinset) : G.Connected := by
  classical
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [connected_iff_exists_forall_reachable]
  let r : V := Classical.choice hV
  refine ⟨r, fun w => ?_⟩
  by_contra hnreach
  let c : G.ConnectedComponent := G.connectedComponentMk r
  let S : Finset V := c.supp.toFinset
  let T : Finset V := Sᶜ
  have hrS : r ∈ S := by simp [S, c]
  have hwS : w ∉ S := by
    simp only [S, Set.mem_toFinset, not_false_eq_true]
    intro hw
    have heq : G.connectedComponentMk w = G.connectedComponentMk r := by
      simpa [c] using (c.mem_supp_iff w).mp hw
    exact hnreach (ConnectedComponent.exact heq).symm
  have hwT : w ∈ T := by simp [T, hwS]
  have hrT : r ∉ T := by simp [T, hrS]
  have hSnon : S.Nonempty := ⟨r, hrS⟩
  have hTnon : T.Nonempty := ⟨w, hwT⟩
  have hSproper : S ≠ univ := by
    intro h
    exact hwS (h.symm ▸ mem_univ w)
  have hTproper : T ≠ univ := by
    intro h
    exact hrT (h.symm ▸ mem_univ r)
  have hcover : G.edgeFinset ⊆
      (G.edgeFinset ∩ S.sym2) ∪ (G.edgeFinset ∩ T.sym2) := by
    intro e he
    induction e with
    | _ a b =>
      have hab : G.Adj a b := by simpa using he
      have habS : a ∈ S ↔ b ∈ S := by
        simpa [S] using c.mem_supp_congr_adj hab
      by_cases ha : a ∈ S
      · apply mem_union_left
        simp [he, ha, habS.mp ha]
      · apply mem_union_right
        have hb : b ∉ S := fun h => ha (habS.mpr h)
        simp [T, he, ha, hb]
  have hcard : #G.edgeFinset ≤
      #(G.edgeFinset ∩ S.sym2) + #(G.edgeFinset ∩ T.sym2) :=
    (card_le_card hcover).trans (card_union_le _ _)
  have hs := hsparse S hSnon hSproper
  have ht := hsparse T hTnon hTproper
  have hparts : S.card + T.card = Fintype.card V := by simp [T]
  have hSpos : 0 < S.card := card_pos.mpr hSnon
  have hTpos : 0 < T.card := card_pos.mpr hTnon
  omega

omit [Fintype V] [DecidableEq V] in
private theorem tour_of_spanning_cycle {G : SimpleGraph V} {r : V} (p : G.Walk r r)
    (hp : p.IsCycle) (hv : p.toSubgraph.verts = Set.univ) :
    ∃ l : List V, TSPRealTours.IsTour r l ∧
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
    rw [p.support_eq_cons, htail, List.mem_cons, List.mem_append, List.mem_singleton] at hvs
    tauto
  refine ⟨l, ⟨hnodup, hrnot, hcover⟩, ?_⟩
  simp only [SelectedCutTours.arcs]
  rw [← hfirst, ← htail, ← p.map_fst_darts, ← p.map_snd_darts]
  simpa [List.unzip_eq_map, Function.comp_def] using
    (List.zip_unzip (p.darts.map fun d => (d.fst, d.snd)))

private theorem exists_cycle_of_connected_two_regular
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v = 2) :
    ∃ P : Equiv.Perm V, P.IsCycleOn Set.univ ∧
      ∀ i j, G.Adj i j ↔ P i = j ∨ P j = i := by
  classical
  have hcycles : G.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card']
    exact hdeg v
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r : V := Classical.choice hV
  let c : G.ConnectedComponent := G.connectedComponentMk r
  have hcsupp : c.supp = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    exact (c.mem_supp_iff v).mpr (by
      change G.connectedComponentMk v = G.connectedComponentMk r
      exact ConnectedComponent.sound (hconn v r))
  have hnr : (G.neighborSet r).Nonempty := by
    have hc : 0 < #(G.neighborFinset r) := by
      rw [G.card_neighborFinset_eq_degree, hdeg r]
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hc
    exact ⟨w, by simpa using hw⟩
  obtain ⟨p, hp, hpverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) (v := r) (by
        simp [c]) hnr
  have hpverts' : p.toSubgraph.verts = Set.univ := hpverts.trans hcsupp
  obtain ⟨l, ht, harcs⟩ := tour_of_spanning_cycle p hp hpverts'
  obtain ⟨P, hParcs, hPconn, _⟩ :=
    TourDecomposition.exists_perm_of_isTour r l ht
  have hadj (i j : V) : G.Adj i j ↔
      (i, j) ∈ SelectedCutTours.arcs r l r ∨
        (j, i) ∈ SelectedCutTours.arcs r l r := by
    have hi : i ∈ p.toSubgraph.verts := hpverts'.symm ▸ Set.mem_univ i
    rw [← hp.adj_toSubgraph_iff_of_isCycles hcycles hi j]
    rw [← p.toSubgraph.mem_edgeSet, p.mem_edges_toSubgraph]
    simp only [SimpleGraph.Walk.edges, List.mem_map]
    rw [harcs]
    simp only [List.mem_map]
    constructor
    · rintro ⟨d, hd, he⟩
      have hor : d.toProd = (i, j) ∨ d.toProd = (j, i) := by
        simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using he
      rcases hor with h | h
      · left
        exact ⟨d, hd, h⟩
      · right
        exact ⟨d, hd, h⟩
    · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
      · refine ⟨d, hd, ?_⟩
        simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using Or.inl h
      · refine ⟨d, hd, ?_⟩
        simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using Or.inr h
  have hPcycle : P.IsCycleOn Set.univ := by
    refine ⟨⟨Set.mapsTo_univ _ _, P.injective.injOn, ?_⟩, ?_⟩
    · intro x _
      obtain ⟨i, hi⟩ := P.surjective x
      exact ⟨i, Set.mem_univ _, hi⟩
    · intro x _ y _
      have he := hPconn (fun u => decide (P.SameCycle x u))
        (fun i => by simp only [Equiv.Perm.sameCycle_apply_right]) x y
      simpa [Equiv.Perm.SameCycle.rfl] using he
  refine ⟨P, hPcycle, fun i j => ?_⟩
  rw [hadj, hParcs i j, hParcs j i]

/-- One more edge suffices to complete a Hamiltonian cycle. -/
theorem exists_cycle_except_of_sparse_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 5 ≤ Fintype.card V)
    (hsparse : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      #(G.edgeFinset ∩ S.sym2) ≤ S.card - 1)
    (hmax : ∀ v, G.degree v ≤ 2)
    (hmany : Fintype.card V - 1 ≤ #G.edgeFinset) :
    ∃ P : Equiv.Perm V, P.IsCycleOn Set.univ ∧
      ∃ a : V, ∀ i, i ≠ a → G.Adj i (P i) := by
  classical
  let n := Fintype.card V
  let m := #G.edgeFinset
  have hconn := connected_of_almost_sparse_graph G hn hsparse hmany
  by_cases hfull : n ≤ m
  · have hle (v) (_ : v ∈ univ) : G.degree v ≤ 2 := hmax v
    have hsum : (∑ v, G.degree v) = ∑ _v : V, 2 := by
      refine le_antisymm (sum_le_sum hle) ?_
      rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,nsmul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left 2 hfull
    have hdeg (v : V) : G.degree v = 2 :=
      (sum_eq_sum_iff_of_le hle).mp hsum v (mem_univ v)
    obtain ⟨P,hP,hPadj⟩ := exists_cycle_of_connected_two_regular G (by omega) hconn hdeg
    let a : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
    refine ⟨P, hP, a, fun i _ => ?_⟩
    exact (hPadj i (P i)).mpr (Or.inl rfl)
  have hm : m = n - 1 := by
    have hlt : m < n := lt_of_not_ge hfull
    omega
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos (v : V) : 0 < G.degree v := by
    obtain ⟨w, hw⟩ := exists_ne v
    apply (G.degree_pos_iff_exists_adj v).mpr
    exact (hconn v w).elim fun p => by
      cases p with
      | nil => exact (hw rfl).elim
      | cons h _ => exact ⟨_, h⟩
  have hsumdef : ∑ v : V, (2 - G.degree v) = 2 := by
    rw [sum_tsub_distrib univ (fun _ _ => hmax _)]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [G.sum_degrees_eq_twice_card_edges]
    change n * 2 - 2 * m = 2
    rw [hm]
    omega
  have hex : ∃ a : V, 0 < 2 - G.degree a := by
    have hne : ∑ v : V, (2 - G.degree v) ≠ 0 := by rw [hsumdef]; omega
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) hne
    exact ⟨a, Nat.pos_of_ne_zero ha⟩
  obtain ⟨a, ha⟩ := hex
  have hdega : G.degree a = 1 := by have := hpos a; omega
  have hdefa : 2 - G.degree a = 1 := by omega
  have hsumrest : ∑ v ∈ univ.erase a, (2 - G.degree v) = 1 := by
    have hsplit := sum_erase_add univ (fun v => 2 - G.degree v) (mem_univ a)
    rw [hsumdef] at hsplit
    change (∑ v ∈ univ.erase a, (2 - G.degree v)) + (2 - G.degree a) = 2 at hsplit
    rw [hdefa] at hsplit
    omega
  have hexb : ∃ b ∈ univ.erase a, 0 < 2 - G.degree b := by
    have hne : ∑ b ∈ univ.erase a, (2 - G.degree b) ≠ 0 := by
      rw [hsumrest]
      omega
    obtain ⟨b, hb, hbn⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact ⟨b, hb, Nat.pos_of_ne_zero hbn⟩
  obtain ⟨b, hbmem, hb⟩ := hexb
  have hab : a ≠ b := by simpa using (mem_erase.mp hbmem).1.symm
  have hdegb : G.degree b = 1 := by have := hpos b; omega
  have hdefb : 2 - G.degree b = 1 := by omega
  have hdegother (i : V) (hia : i ≠ a) (hib : i ≠ b) : G.degree i = 2 := by
    have hsub : ∑ v ∈ ({b, i} : Finset V), (2 - G.degree v) ≤
        ∑ v ∈ univ.erase a, (2 - G.degree v) :=
      sum_le_sum_of_subset_of_nonneg (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · simpa using hab.symm
        · simp [hia]) (fun _ _ _ => Nat.zero_le _)
    have hidef : 2 - G.degree i = 0 := by
      have heq : ∑ v ∈ ({b, i} : Finset V), (2 - G.degree v) =
          (2 - G.degree b) + (2 - G.degree i) := by
        rw [sum_insert (by simpa using Ne.symm hib), sum_singleton]
      rw [hsumrest, heq, hdefb] at hsub
      omega
    have := hpos i
    have := hmax i
    omega
  have hnab : ¬G.Adj a b := by
    intro hadj
    have huniqA {x : V} (hx : G.Adj a x) : x = b := by
      have hc : #(G.neighborFinset a) ≤ 1 := by
        rw [G.card_neighborFinset_eq_degree, hdega]
      exact (card_le_one.mp hc) x (by simpa using hx) b (by simpa using hadj)
    have huniqB {x : V} (hx : G.Adj b x) : x = a := by
      have hc : #(G.neighborFinset b) ≤ 1 := by
        rw [G.card_neighborFinset_eq_degree, hdegb]
      exact (card_le_one.mp hc) x (by simpa using hx) a (by simpa using hadj.symm)
    let K : G.Subgraph := (⊤ : G.Subgraph).induce (↑({a, b} : Finset V) : Set V)
    have hclosed (v : V) (hv : v ∈ K.verts) (w : V) (hvw : G.Adj v w) : K.Adj v w := by
      have hv' : v = a ∨ v = b := by simpa [K, eq_comm] using hv
      rcases hv' with rfl | rfl
      · have hw : w = b := huniqA hvw
        subst w
        simp [K, hab, hadj]
      · have hw : w = a := huniqB hvw
        subst w
        simpa [K, hab] using hvw
    have hcardab : ({a, b} : Finset V).card = 2 := by simp [hab]
    have hlt : ({a, b} : Finset V).card < Fintype.card V := by omega
    obtain ⟨z, _, hz⟩ := exists_mem_not_mem_of_card_lt_card
      (s := ({a, b} : Finset V)) (t := univ) hlt
    have hzK := (hconn a z).mem_subgraphVerts hclosed (by simp [K])
    exact hz (by simpa [K] using hzK)
  let H : SimpleGraph V := G ⊔ edge a b
  have hHconn : H.Connected := hconn.mono le_sup_left
  have hHdeg (i : V) : H.degree i = 2 := by
    by_cases hia : i = a
    · subst i
      have heq : H.neighborFinset a = insert b (G.neighborFinset a) := by
        ext x
        simp [H, edge_adj, hab, hab.symm, or_comm]
        aesop
      change #(H.neighborFinset a) = 2
      have hcarda : #(G.neighborFinset a) = 1 := by
        rw [G.card_neighborFinset_eq_degree]
        exact hdega
      rw [heq, card_insert_of_not_mem (by simpa using hnab), hcarda]
    by_cases hib : i = b
    · subst i
      have heq : H.neighborFinset b = insert a (G.neighborFinset b) := by
        ext x
        simp [H, edge_adj, hab, hab.symm, or_comm]
        aesop
      change #(H.neighborFinset b) = 2
      have hnba : ¬G.Adj b a := fun h => hnab h.symm
      have hcardb : #(G.neighborFinset b) = 1 := by
        rw [G.card_neighborFinset_eq_degree]
        exact hdegb
      rw [heq, card_insert_of_not_mem (by simpa using hnba), hcardb]
    · have heq : H.neighborFinset i = G.neighborFinset i := by
        ext x
        simp [H, edge_adj, hia, hib]
      change #(H.neighborFinset i) = 2
      rw [heq, G.card_neighborFinset_eq_degree, hdegother i hia hib]
  obtain ⟨P, hP, hPadj⟩ :=
    exists_cycle_of_connected_two_regular H (by omega) hHconn hHdeg
  have hedge : P a = b ∨ P b = a := by
    have : H.Adj a b := by simp [H, edge_adj, hab]
    exact (hPadj a b).mp this
  have hnotboth : ¬(P a = b ∧ P b = a) := by
    rintro ⟨hpa, hpb⟩
    have hcardab : ({a, b} : Finset V).card = 2 := by simp [hab]
    have hlt : ({a, b} : Finset V).card < Fintype.card V := by omega
    obtain ⟨z, _, hz⟩ := exists_mem_not_mem_of_card_lt_card
      (s := ({a, b} : Finset V)) (t := univ) hlt
    have hpow (k : ℕ) : (P ^ k) a = a ∨ (P ^ k) a = b := by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h
        · rw [h, hpa]
          exact Or.inr rfl
        · rw [h, hpb]
          exact Or.inl rfl
    have hP' : P.IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hP
    obtain ⟨k, _, hk⟩ := hP'.exists_pow_eq (mem_univ a) (mem_univ z)
    exact hz (by simpa [hk] using hpow k)
  rcases hedge with hpa | hpb
  · refine ⟨P, hP, a, fun i hia => ?_⟩
    have hHi : H.Adj i (P i) := (hPadj i (P i)).mpr (Or.inl rfl)
    rcases hHi with hGi | hei
    · exact hGi
    · simp [H, edge_adj] at hei
      rcases hei with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact (hia rfl).elim
      · exact (hnotboth ⟨hpa, h⟩).elim
  · refine ⟨P, hP, b, fun i hib => ?_⟩
    have hHi : H.Adj i (P i) := (hPadj i (P i)).mpr (Or.inl rfl)
    rcases hHi with hGi | hei
    · exact hGi
    · simp [H, edge_adj] at hei
      rcases hei with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact (hnotboth ⟨h, hpb⟩).elim
      · exact (hib rfl).elim

#print axioms exists_cycle_except_of_sparse_graph

end
end FractionalCuts
