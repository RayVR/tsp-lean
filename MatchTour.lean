import MatchSwitch
import TourCertificate
import TourPermutation
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# A tour from two connected matchings

The union of two disjoint matchings has degree two at each vertex. If their common
invariant colorings are constant, this graph is one Hamiltonian cycle.
-/

namespace FundamentalMatch

open Finset SimpleGraph TSPRealTours

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

private def matchingGraph (M H : W → W) (hM : IsMatching M) (hH : IsMatching H) :
    SimpleGraph W where
  Adj p q := q = M p ∨ q = H p
  symm := by
    intro p q hpq
    rcases hpq with rfl | rfl
    · exact Or.inl (hM.1 p).symm
    · exact Or.inr (hH.1 p).symm
  loopless := by
    intro p hp
    rcases hp with hp | hp
    · exact hM.2 p hp.symm
    · exact hH.2 p hp.symm

omit [Fintype W] [DecidableEq W] in
private theorem tour_of_spanning_cycle {G : SimpleGraph W} {r : W} (p : G.Walk r r)
    (hp : p.IsCycle) (hv : p.toSubgraph.verts = Set.univ) :
    ∃ l : List W, IsTour r l ∧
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
  have hcover (v : W) : v = r ∨ v ∈ l := by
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

omit [Fintype W] in
private theorem edgeUse_pos_iff {a b x y : W} :
    0 < TourCertificate.edgeUse a b x y ↔
      (a, b) = (x, y) ∨ (b, a) = (x, y) := by
  by_cases h₁ : a = x ∧ b = y <;> by_cases h₂ : b = x ∧ a = y <;>
    simp [TourCertificate.edgeUse, h₁, h₂, Prod.ext_iff, eq_comm]

omit [Fintype W] in
private theorem pathEdgeCount_pos_iff {a b r z : W} {l : List W} :
    0 < TourCertificate.pathEdgeCount a b r l z ↔
      (a, b) ∈ SelectedCutTours.arcs r l z ∨
        (b, a) ∈ SelectedCutTours.arcs r l z := by
  induction l generalizing r with
  | nil => simpa [TourCertificate.pathEdgeCount, SelectedCutTours.arcs] using
      (edgeUse_pos_iff (a := a) (b := b) (x := r) (y := z))
  | cons x l ih =>
      rw [TourCertificate.pathEdgeCount, Nat.add_pos_iff_pos_or_pos,
        edgeUse_pos_iff, ih, SelectedCutTours.arcs_cons]
      simp only [List.mem_cons]
      tauto

private theorem matching_ne (M H : W → W) (hM : IsMatching M) (hH : IsMatching H)
    (hcard : 3 ≤ Fintype.card W)
    (hconn : ∀ b : W → Bool, Invariant M b → Invariant H b → GloballyConstant b) :
    ∀ p, M p ≠ H p := by
  intro p heq
  let S : Finset W := {p, M p}
  have hScard : S.card = 2 := by simp [S, Ne.symm (hM.2 p)]
  have hlt : S.card < Fintype.card W := by omega
  obtain ⟨x, _, hx⟩ := exists_mem_not_mem_of_card_lt_card
    (s := S) (t := univ) hlt
  let b : W → Bool := fun q ↦ decide (q ∈ S)
  have hbM : Invariant M b := by
    intro q
    rw [decide_eq_decide]
    simp only [S, mem_insert, mem_singleton]
    constructor
    · intro h
      rcases h with h | h
      · right
        exact hM.1.injective (h.trans (hM.1 p).symm)
      · left
        exact hM.1.injective h
    · intro h
      rcases h with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (hM.1 p)
  have hHp : H p = M p := heq.symm
  have hHMp : H (M p) = p := by rw [← hHp, hH.1 p]
  have hbH : Invariant H b := by
    intro q
    rw [decide_eq_decide]
    simp only [S, mem_insert, mem_singleton]
    constructor
    · intro h
      rcases h with h | h
      · right
        exact hH.1.injective (h.trans hHMp.symm)
      · left
        exact hH.1.injective (h.trans hHp.symm)
    · intro h
      rcases h with rfl | rfl
      · exact Or.inr hHp
      · exact Or.inl hHMp
  have hb := hconn b hbM hbH p x
  have hbp : b p = true := by simp [b, S]
  have hx' : x ≠ p ∧ x ≠ M p := by simpa [S] using hx
  have hbx : b x = false := by simp [b, S, hx'.1, hx'.2]
  rw [hbp, hbx] at hb
  contradiction

private theorem graph_connected (M H : W → W) (hM : IsMatching M) (hH : IsMatching H)
    (hW : Nonempty W)
    (hconn : ∀ b : W → Bool, Invariant M b → Invariant H b → GloballyConstant b) :
    (matchingGraph M H hM hH).Connected := by
  classical
  let G := matchingGraph M H hM hH
  rw [connected_iff_exists_forall_reachable]
  let r : W := Classical.choice hW
  refine ⟨r, fun q => ?_⟩
  let b : W → Bool := fun x ↦ decide (G.Reachable r x)
  have hbM : Invariant M b := by
    intro x
    rw [decide_eq_decide]
    constructor
    · intro h
      exact h.trans (by
        apply Adj.reachable
        exact Or.inl (hM.1 x).symm)
    · intro h
      exact h.trans (by
        apply Adj.reachable
        exact Or.inl rfl)
  have hbH : Invariant H b := by
    intro x
    rw [decide_eq_decide]
    constructor
    · intro h
      exact h.trans (by
        apply Adj.reachable
        exact Or.inr (hH.1 x).symm)
    · intro h
      exact h.trans (by
        apply Adj.reachable
        exact Or.inr rfl)
  have heq := hconn b hbM hbH r q
  have hroot : b r = true := by
    change decide (G.Reachable r r) = true
    exact decide_eq_true (Reachable.refl r)
  rw [hroot] at heq
  simpa [b] using heq.symm

private theorem graph_isCycles (M H : W → W) (hM : IsMatching M) (hH : IsMatching H)
    (hne : ∀ p, M p ≠ H p) : (matchingGraph M H hM hH).IsCycles := by
  intro p _
  letI : Fintype ((matchingGraph M H hM hH).neighborSet p) := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card']
  have heq : ((matchingGraph M H hM hH).neighborSet p).toFinset = {M p, H p} := by
    ext q
    simp [matchingGraph, eq_comm]
  rw [heq]
  simp [hne p]

/-- Two connected perfect matchings are one Hamiltonian tour. -/
theorem matching_tour_point (M H : W → W) (hM : IsMatching M) (hH : IsMatching H)
    (hcard : 3 ≤ Fintype.card W)
    (hconn : ∀ b : W → Bool, Invariant M b → Invariant H b → GloballyConstant b)
    (r : W) :
    (fun p q => (if q = M p then 1 else 0 : ℝ) +
      (if q = H p then 1 else 0)) ∈ TourHull.points r := by
  classical
  let G := matchingGraph M H hM hH
  have hne := matching_ne M H hM hH hcard hconn
  have hcycles : G.IsCycles := graph_isCycles M H hM hH hne
  have hW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hconnected : G.Connected := graph_connected M H hM hH hW hconn
  let c : G.ConnectedComponent := G.connectedComponentMk r
  have hcsupp : c.supp = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    exact (c.mem_supp_iff v).mpr (by
      change G.connectedComponentMk v = G.connectedComponentMk r
      exact ConnectedComponent.sound (hconnected v r))
  have hnr : (G.neighborSet r).Nonempty := ⟨M r, Or.inl rfl⟩
  obtain ⟨p, hp, hpverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) (v := r) (by simp [c]) hnr
  have hpverts' : p.toSubgraph.verts = Set.univ := hpverts.trans hcsupp
  obtain ⟨l, ht, harcs⟩ := tour_of_spanning_cycle p hp hpverts'
  have heq : TourCertificate.tourEdge r l =
      fun p q => (if q = M p then 1 else 0 : ℝ) +
        (if q = H p then 1 else 0) := by
    funext i j
    rw [TourCertificate.tourEdge_eq_count]
    have h01 := (TourCertificate.tourEdge_mem_points hcard ht).2.1 i j
    rw [TourCertificate.tourEdge_eq_count] at h01
    have hadj : G.Adj i j ↔
        (i, j) ∈ SelectedCutTours.arcs r l r ∨
          (j, i) ∈ SelectedCutTours.arcs r l r := by
      have hi : i ∈ p.toSubgraph.verts := hpverts'.symm ▸ Set.mem_univ i
      rw [← hp.adj_toSubgraph_iff_of_isCycles hcycles hi j]
      rw [← p.toSubgraph.mem_edgeSet, p.mem_edges_toSubgraph]
      simp only [SimpleGraph.Walk.edges, List.mem_map]
      rw [harcs]
      simp only [List.mem_map]
      constructor
      · rintro ⟨d, hd, hdedge⟩
        have hor : d.toProd = (i, j) ∨ d.toProd = (j, i) := by
          simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using hdedge
        rcases hor with h | h
        · exact Or.inl ⟨d, hd, h⟩
        · exact Or.inr ⟨d, hd, h⟩
      · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
        · refine ⟨d, hd, ?_⟩
          simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using Or.inl h
        · refine ⟨d, hd, ?_⟩
          simpa [SimpleGraph.Dart.edge, Sym2.eq_iff] using Or.inr h
    have hcountpos : 0 < TourCertificate.pathEdgeCount i j r l r ↔ G.Adj i j := by
      rw [hadj]
      exact pathEdgeCount_pos_iff
    by_cases ha : G.Adj i j
    · have hpos := hcountpos.mpr ha
      rcases h01 with hzero | hone
      · have hc0 : TourCertificate.pathEdgeCount i j r l r = 0 :=
          Nat.cast_eq_zero.mp hzero
        omega
      · have hc1 : TourCertificate.pathEdgeCount i j r l r = 1 :=
          Nat.cast_eq_one.mp hone
        rw [hc1]
        rcases ha with ha | ha
        · rw [ha]
          simp [hne i]
        · rw [ha]
          simp [Ne.symm (hne i)]
    · have hzero : TourCertificate.pathEdgeCount i j r l r = 0 :=
        Nat.eq_zero_of_not_pos (mt hcountpos.mp ha)
      rw [hzero]
      have hnot : j ≠ M i ∧ j ≠ H i := not_or.mp ha
      simp [hnot.1, hnot.2]
  rw [← heq]
  exact TourCertificate.tourEdge_mem_points hcard ht

#print axioms matching_tour_point

end
end FundamentalMatch
