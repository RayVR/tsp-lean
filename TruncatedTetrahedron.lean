import CubicConnector

/-!
# Truncated tetrahedron example for cubic connectors

The truncated tetrahedron replaces each vertex of `K4` with a triangle.
Each vertex is an ordered pair of different labels in `Fin 4`.
Two vertices are adjacent when they have the same first coordinate or reversed coordinates.

The following properties hold.
- It is a simple 3-regular graph with 12 vertices and 18 edges.
- Each nonconstant vertex cut has a minimum of 3 edges (`h3g`).
- It has no 4-cycle (`hfour`), but it has a triangle (`htri` is false).
- It has a nontrivial 3-edge cut around one triangle (`h4g` is false).
- Each edge between two triangles obeys `ClearRoot`, and triangles meet its two endpoints.
- The incidence data give a connector at a clear root edge.
-/

namespace CutParityLaw.Triangles.TruncatedTetrahedron

open Finset SimpleGraph RailBridge RailBridge.Subdivision

noncomputable section

/-- A vertex of the truncated tetrahedron is an ordered pair of different labels in `Fin 4`. -/
abbrev Vertex := { p : Fin 4 × Fin 4 // p.1 ≠ p.2 }

/-- Make a vertex from two different labels in `Fin 4`. -/
def mkVertex (i j : Fin 4) (h : i ≠ j) : Vertex :=
  ⟨(i, j), h⟩

/-- Two vertices are equal when their two coordinates match. -/
theorem vertex_ext {u v : Vertex} (h1 : u.1.1 = v.1.1) (h2 : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h1 h2)

/-- Reverse the two coordinates of a vertex. -/
def rev (u : Vertex) : Vertex :=
  ⟨(u.1.2, u.1.1), u.2.symm⟩

@[simp] theorem rev_fst (u : Vertex) : (rev u).1.1 = u.1.2 := rfl
@[simp] theorem rev_snd (u : Vertex) : (rev u).1.2 = u.1.1 := rfl
@[simp] theorem rev_rev (u : Vertex) : rev (rev u) = u :=
  vertex_ext rfl rfl

theorem rev_ne (u : Vertex) : rev u ≠ u := by
  intro h
  exact u.2 (congrArg (fun v : Vertex => v.1.1) h).symm

/-- Two vertices are adjacent when they have the same first coordinate or reversed coordinates. -/
def adjRel (u v : Vertex) : Prop :=
  (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2) ∨ (u.1.1 = v.1.2 ∧ u.1.2 = v.1.1)

instance instDecidableAdjRel : DecidableRel adjRel := fun u v => by
  unfold adjRel
  infer_instance

/-- The truncated tetrahedron as a simple graph on `Vertex`. -/
def graph : SimpleGraph Vertex where
  Adj := adjRel
  symm := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  loopless := by
    intro u h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 rfl
    · exact u.2 h1

instance instDecidableGraphAdj : DecidableRel graph.Adj :=
  instDecidableAdjRel

theorem adj_iff (u v : Vertex) :
    graph.Adj u v ↔ (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2) ∨ (u.1.1 = v.1.2 ∧ u.1.2 = v.1.1) :=
  Iff.rfl

theorem adj_rev (u : Vertex) : graph.Adj u (rev u) :=
  Or.inr ⟨rfl, rfl⟩

theorem adj_of_same_fst {u v : Vertex} (h1 : u.1.1 = v.1.1) (h2 : u.1.2 ≠ v.1.2) :
    graph.Adj u v :=
  Or.inl ⟨h1, h2⟩

theorem eq_rev_of_adj_ne_fst {u v : Vertex} (hadj : graph.Adj u v) (h1 : u.1.1 ≠ v.1.1) :
    v = rev u := by
  rcases hadj with ⟨hf, _⟩ | ⟨h12, h21⟩
  · exact (h1 hf).elim
  · exact vertex_ext h21.symm h12.symm

/-- The external edge between a vertex and its reversed pair. -/
def extEdge (u : Vertex) : ↥graph.edgeSet :=
  ⟨s(u, rev u), graph.mem_edgeSet.mpr (adj_rev u)⟩

/-!
## Incidence and 3-regularity
-/

/-- The two internal neighbors of a vertex inside its triangle. -/
def intNeighbors (u : Vertex) : Finset Vertex :=
  univ.filter fun v : Vertex => v.1.1 = u.1.1 ∧ v.1.2 ≠ u.1.2

theorem rev_not_mem_intNeighbors (u : Vertex) : rev u ∉ intNeighbors u := by
  simp only [intNeighbors, mem_filter, mem_univ, true_and, rev_fst]
  intro h
  exact u.2 h.1.symm

/-- The neighbor set of `u` has `rev u` and the two internal triangle neighbors. -/
theorem neighborFinset_eq (u : Vertex) :
    graph.neighborFinset u = insert (rev u) (intNeighbors u) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, adj_iff, mem_insert, intNeighbors,
    mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exact Or.inl (vertex_ext h2.symm h1.symm)
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩

theorem card_intNeighbors (u : Vertex) : (intNeighbors u).card = 2 := by
  have hbij : (intNeighbors u).card = ((univ.erase u.1.1).erase u.1.2).card := by
    refine Finset.card_bij (fun v _ => v.1.2) ?_ ?_ ?_
    · intro v hv
      simp only [intNeighbors, mem_filter, mem_univ, true_and] at hv
      simp only [mem_erase, mem_univ, and_true]
      refine ⟨hv.2, ?_⟩
      intro heq
      exact v.2 (hv.1.trans heq.symm)
    · intro v₁ hv₁ v₂ hv₂ h2
      simp only [intNeighbors, mem_filter, mem_univ, true_and] at hv₁ hv₂
      exact vertex_ext (hv₁.1.trans hv₂.1.symm) h2
    · intro k hk
      simp only [mem_erase, mem_univ, and_true] at hk
      refine ⟨mkVertex u.1.1 k hk.2.symm, ?_, rfl⟩
      simp [intNeighbors, mkVertex, hk.1]
  rw [hbij]
  have hmem : u.1.2 ∈ (univ : Finset (Fin 4)).erase u.1.1 := by
    simp [u.2.symm]
  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (mem_univ u.1.1)]
  simp

/-- The truncated tetrahedron is 3-regular. -/
theorem graph_isRegularOfDegree : graph.IsRegularOfDegree 3 := by
  intro u
  rw [SimpleGraph.degree, neighborFinset_eq,
    Finset.card_insert_of_not_mem (rev_not_mem_intNeighbors u), card_intNeighbors]

/-- The truncated tetrahedron has 12 vertices. -/
theorem card_vertex : Fintype.card Vertex = 12 := by
  have heq : Fintype.card Vertex = ∑ i : Fin 4, ((univ : Finset (Fin 4)).erase i).card := by
    rw [Fintype.card_subtype]
    have hprod :
        (univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) =
          univ.biUnion fun i : Fin 4 =>
            ((univ : Finset (Fin 4)).erase i).map
              ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨i, j⟩
      simp [ne_comm]
    rw [hprod, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      exact Finset.card_map _
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hpi hpj
      simp only [mem_map, mem_erase, mem_univ, and_true, Function.Embedding.coeFn_mk] at hpi hpj
      rcases hpi with ⟨a, _, rfl⟩
      rcases hpj with ⟨b, _, hEq⟩
      exact hij (Prod.mk.inj hEq).1.symm
  rw [heq]
  have hterm : ∀ i : Fin 4, ((univ : Finset (Fin 4)).erase i).card = 3 := by
    intro i
    rw [Finset.card_erase_of_mem (mem_univ i)]
    simp
  simp [hterm]

/-- The truncated tetrahedron has 18 edges. -/
theorem card_edgeSet : Fintype.card ↥graph.edgeSet = 18 := by
  have hhand := graph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Vertex, graph.degree v = 3 * Fintype.card Vertex := by
    simp [graph_isRegularOfDegree.degree_eq, mul_comm]
  rw [hdeg, card_vertex] at hhand
  have hedge : graph.edgeFinset.card = Fintype.card ↥graph.edgeSet := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  omega

/-- The edge count is more than 3. -/
theorem three_lt_card_edgeSet : 3 < Fintype.card ↥graph.edgeSet := by
  rw [card_edgeSet]
  omega

/-- Each vertex has 3 incident edges. -/
theorem card_incidenceFinset (u : Vertex) : (graph.incidenceFinset u).card = 3 := by
  rw [graph.card_incidenceFinset_eq_degree, graph_isRegularOfDegree.degree_eq]

/-- Each vertex is the start of 3 outgoing darts. -/
theorem card_out_darts (u : Vertex) : Fintype.card { d : graph.Dart // d.fst = u } = 3 := by
  rw [Fintype.card_subtype, graph.dart_fst_fiber_card_eq_degree, graph_isRegularOfDegree.degree_eq]

/-- The truncated tetrahedron has 36 darts. -/
theorem card_darts : Fintype.card graph.Dart = 36 := by
  let e : graph.Dart ≃ Σ u : Vertex, { d : graph.Dart // d.fst = u } :=
    { toFun := fun d => ⟨d.fst, ⟨d, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨u, ⟨d, rfl⟩⟩
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [card_out_darts, Finset.sum_const, Finset.card_univ, card_vertex, smul_eq_mul]

/-!
## Cut lower bound (`h3g`) by triangle splits
-/

/-- The set of cut edges for a Boolean vertex map `z`. -/
def cutEdges (z : Vertex → Bool) : Finset ↥graph.edgeSet :=
  univ.filter fun e : ↥graph.edgeSet => ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v

/-- Triangle `i` is a split triangle when two of its vertices have different colors. -/
def IsSplit (z : Vertex → Bool) (i : Fin 4) : Prop :=
  ∃ u v : Vertex, u.1.1 = i ∧ v.1.1 = i ∧ z u ≠ z v

instance instDecidableIsSplit (z : Vertex → Bool) : DecidablePred (IsSplit z) := fun i => by
  unfold IsSplit
  infer_instance

/-- The internal cut edges inside triangle `i`. -/
def intCut (z : Vertex → Bool) (i : Fin 4) : Finset ↥graph.edgeSet :=
  univ.filter fun e : ↥graph.edgeSet =>
    ∃ u v : Vertex, e.1 = s(u, v) ∧ u.1.1 = i ∧ v.1.1 = i ∧ z u ≠ z v

/-- The external cut edges between different triangles. -/
def extCut (z : Vertex → Bool) : Finset ↥graph.edgeSet :=
  univ.filter fun e : ↥graph.edgeSet =>
    ∃ u : Vertex, e.1 = s(u, rev u) ∧ z u ≠ z (rev u)

private theorem intCut_subset_cutEdges (z : Vertex → Bool) (i : Fin 4) :
    intCut z i ⊆ cutEdges z := by
  intro e he
  simp only [intCut, cutEdges, mem_filter, mem_univ, true_and] at he ⊢
  rcases he with ⟨u, v, huv, _, _, hne⟩
  exact ⟨u, v, huv, hne⟩

private theorem extCut_subset_cutEdges (z : Vertex → Bool) :
    extCut z ⊆ cutEdges z := by
  intro e he
  simp only [extCut, cutEdges, mem_filter, mem_univ, true_and] at he ⊢
  rcases he with ⟨u, hu, hne⟩
  exact ⟨u, rev u, hu, hne⟩

private theorem disjoint_intCut_of_ne (z : Vertex → Bool) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (intCut z i) (intCut z j) := by
  rw [Finset.disjoint_left]
  intro e hei hej
  simp only [intCut, mem_filter, mem_univ, true_and] at hei hej
  rcases hei with ⟨u, v, huv, hu, _, _⟩
  rcases hej with ⟨u', v', huv', hu', hv', _⟩
  have hEq : s(u, v) = s(u', v') := huv.symm.trans huv'
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hij (hu.symm.trans hu')
  · exact hij (hu.symm.trans hv')

private theorem disjoint_intCut_extCut (z : Vertex → Bool) (i : Fin 4) :
    Disjoint (intCut z i) (extCut z) := by
  rw [Finset.disjoint_left]
  intro e hei hee
  simp only [intCut, extCut, mem_filter, mem_univ, true_and] at hei hee
  rcases hei with ⟨u, v, huv, hu, hv, _⟩
  rcases hee with ⟨w, hw, _⟩
  have hEq : s(u, v) = s(w, rev w) := huv.symm.trans hw
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, hvr⟩ | ⟨rfl, hvr⟩
  · have hsame : u.1.1 = (rev u).1.1 := hu.trans (hvr ▸ hv).symm
    exact u.2 hsame
  · have hsame : (rev w).1.1 = w.1.1 := hu.trans (hvr ▸ hv).symm
    exact w.2 hsame.symm

/-- Each split triangle gives a minimum of 2 internal cut edges. -/
theorem two_le_card_intCut_of_isSplit (z : Vertex → Bool) {i : Fin 4} (hs : IsSplit z i) :
    2 ≤ (intCut z i).card := by
  rcases hs with ⟨u, v, hui, hvi, hne⟩
  have huv_snd : u.1.2 ≠ v.1.2 := by
    intro h
    apply hne
    rw [vertex_ext (hui.trans hvi.symm) h]
  have hrem_card : (((univ : Finset (Fin 4)).erase i).erase u.1.2 |>.erase v.1.2).card = 1 := by
    have hu_mem : u.1.2 ∈ (univ : Finset (Fin 4)).erase i := by
      simp [hui ▸ u.2.symm]
    have hv_mem : v.1.2 ∈ ((univ : Finset (Fin 4)).erase i).erase u.1.2 := by
      simp [huv_snd.symm, hvi ▸ v.2.symm]
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem,
      Finset.card_erase_of_mem (mem_univ i)]
    simp
  have hrem_pos : 0 < (((univ : Finset (Fin 4)).erase i).erase u.1.2 |>.erase v.1.2).card := by
    rw [hrem_card]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hrem_pos
  simp only [mem_erase, mem_univ, and_true] at hk
  rcases hk with ⟨hkv, hku, hki⟩
  let w : Vertex := mkVertex i k hki.symm
  have hwi : w.1.1 = i := rfl
  have hadj_uv : graph.Adj u v := adj_of_same_fst (hui.trans hvi.symm) huv_snd
  have hadj_uw : graph.Adj u w := adj_of_same_fst (hui.trans hwi.symm) hku.symm
  have hadj_vw : graph.Adj v w := adj_of_same_fst (hvi.trans hwi.symm) hkv.symm
  let e_uv : ↥graph.edgeSet := ⟨s(u, v), graph.mem_edgeSet.mpr hadj_uv⟩
  let e_uw : ↥graph.edgeSet := ⟨s(u, w), graph.mem_edgeSet.mpr hadj_uw⟩
  let e_vw : ↥graph.edgeSet := ⟨s(v, w), graph.mem_edgeSet.mpr hadj_vw⟩
  have he_uv : e_uv ∈ intCut z i := by
    simp only [intCut, mem_filter, mem_univ, true_and]
    exact ⟨u, v, rfl, hui, hvi, hne⟩
  by_cases hzw : z w = z u
  · have hvw_ne : z v ≠ z w := by
      rw [hzw]
      exact hne.symm
    have he_vw : e_vw ∈ intCut z i := by
      simp only [intCut, mem_filter, mem_univ, true_and]
      exact ⟨v, w, rfl, hvi, hwi, hvw_ne⟩
    have hdiff : e_uv ≠ e_vw := by
      intro h
      have hsym : s(u, v) = s(v, w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hadj_uv.ne h1
      · exact hadj_uw.ne h1
    calc
      2 = ({e_uv, e_vw} : Finset ↥graph.edgeSet).card := by
        rw [Finset.card_pair hdiff]
      _ ≤ (intCut z i).card := by
        apply Finset.card_le_card
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
  · have huw_ne : z u ≠ z w := Ne.symm hzw
    have he_uw : e_uw ∈ intCut z i := by
      simp only [intCut, mem_filter, mem_univ, true_and]
      exact ⟨u, w, rfl, hui, hwi, huw_ne⟩
    have hdiff : e_uv ≠ e_uw := by
      intro h
      have hsym : s(u, v) = s(u, w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hadj_vw.ne h2
      · exact hadj_uw.ne h1
    calc
      2 = ({e_uv, e_uw} : Finset ↥graph.edgeSet).card := by
        rw [Finset.card_pair hdiff]
      _ ≤ (intCut z i).card := by
        apply Finset.card_le_card
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> assumption

/-- If only one triangle is a split triangle, a minimum of one external edge is in the cut. -/
theorem extCut_nonempty_of_unique_split (z : Vertex → Bool) {i : Fin 4}
    (hs : IsSplit z i) (hother : ∀ j : Fin 4, j ≠ i → ¬ IsSplit z j) :
    (extCut z).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hrev_eq : ∀ w : Vertex, z w = z (rev w) := by
    intro w
    by_contra hne
    have hmem : extEdge w ∈ extCut z := by
      simp only [extCut, extEdge, mem_filter, mem_univ, true_and]
      exact ⟨w, rfl, hne⟩
    rw [hempty] at hmem
    exact Finset.not_mem_empty _ hmem
  have hconst : ∀ j : Fin 4, j ≠ i → ∀ a b : Vertex, a.1.1 = j → b.1.1 = j → z a = z b := by
    intro j hji a b ha hb
    by_contra hne
    exact hother j hji ⟨a, b, ha, hb, hne⟩
  rcases hs with ⟨u, v, hui, hvi, hne⟩
  let j : Fin 4 := u.1.2
  let k : Fin 4 := v.1.2
  have hji : j ≠ i := hui ▸ u.2.symm
  have hki : k ≠ i := hvi ▸ v.2.symm
  have hjk : j ≠ k := by
    intro h
    apply hne
    rw [vertex_ext (hui.trans hvi.symm) h]
  let wjk : Vertex := mkVertex j k hjk
  have heq1 : z u = z (rev u) := hrev_eq u
  have heq2 : z (rev u) = z wjk := hconst j hji (rev u) wjk rfl rfl
  have heq3 : z wjk = z (rev wjk) := hrev_eq wjk
  have heq4 : z (rev wjk) = z (rev v) := hconst k hki (rev wjk) (rev v) rfl rfl
  have heq5 : z (rev v) = z v := (hrev_eq v).symm
  exact hne (heq1.trans (heq2.trans (heq3.trans (heq4.trans heq5))))

/-- If no triangle is a split triangle, the cut matches a nonconstant cut of `K4` and has a minimum of 3 edges. -/
theorem three_le_card_cutEdges_of_no_split (z : Vertex → Bool)
    (hnone : ∀ i : Fin 4, ¬ IsSplit z i) (hz : PathSubtour.Nonconstant z) :
    3 ≤ (cutEdges z).card := by
  have hrep_ne : ∀ i : Fin 4, i ≠ i + 1 := by
    intro i
    fin_cases i <;> decide
  let c : Fin 4 → Bool := fun i => z (mkVertex i (i + 1) (hrep_ne i))
  have hzc : ∀ u : Vertex, z u = c u.1.1 := by
    intro u
    by_contra hne
    exact hnone u.1.1 ⟨u, mkVertex u.1.1 (u.1.1 + 1) (hrep_ne u.1.1), rfl, rfl, hne⟩
  let T : Finset (Fin 4) := univ.filter fun i => c i = true
  let F : Finset (Fin 4) := univ.filter fun i => c i = false
  obtain ⟨u₀, v₀, huv₀⟩ := hz
  rw [hzc u₀, hzc v₀] at huv₀
  have hT_pos : 1 ≤ T.card := by
    cases hu : c u₀.1.1
    · have hv : c v₀.1.1 = true := by
        cases hv' : c v₀.1.1 <;> simp_all
      exact Finset.card_pos.mpr ⟨v₀.1.1, by simp [T, hv]⟩
    · exact Finset.card_pos.mpr ⟨u₀.1.1, by simp [T, hu]⟩
  have hF_pos : 1 ≤ F.card := by
    cases hu : c u₀.1.1
    · exact Finset.card_pos.mpr ⟨u₀.1.1, by simp [F, hu]⟩
    · have hv : c v₀.1.1 = false := by
        cases hv' : c v₀.1.1 <;> simp_all
      exact Finset.card_pos.mpr ⟨v₀.1.1, by simp [F, hv]⟩
  have hsum : T.card + F.card = 4 := by
    have hdisj : Disjoint T F := by
      rw [Finset.disjoint_left]
      intro i hiT hiF
      simp only [T, F, mem_filter, mem_univ, true_and] at hiT hiF
      exact Bool.noConfusion (hiT.symm.trans hiF)
    have hunion : T ∪ F = univ := by
      ext i
      simp only [T, F, mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases c i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  have hprod : 3 ≤ (T ×ˢ F).card := by
    rw [Finset.card_product]
    have hT_le : T.card ≤ 3 := by omega
    interval_cases hT : T.card <;> omega
  have hmap : (T ×ˢ F).card ≤ (cutEdges z).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Fin 4 × Fin 4 =>
        if h : p.1 ≠ p.2 then extEdge (mkVertex p.1 p.2 h)
        else extEdge (mkVertex 0 1 (by decide))) ?_ ?_
    · intro p hp
      simp only [mem_product, T, F, mem_filter, mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := by
        intro hEq
        rw [hEq] at hp
        exact Bool.noConfusion (hp.1.symm.trans hp.2)
      simp only [cutEdges, mem_filter, mem_univ, true_and]
      rw [dif_pos hne]
      refine ⟨mkVertex p.1 p.2 hne, rev (mkVertex p.1 p.2 hne), rfl, ?_⟩
      rw [hzc, hzc]
      change c p.1 ≠ c p.2
      rw [hp.1, hp.2]
      decide
    · intro p hp q hq hEq
      simp only [Finset.mem_coe, mem_product, T, F, mem_filter, mem_univ, true_and] at hp hq
      have hp_ne : p.1 ≠ p.2 := fun h => Bool.noConfusion ((h ▸ hp.1).symm.trans hp.2)
      have hq_ne : q.1 ≠ q.2 := fun h => Bool.noConfusion ((h ▸ hq.1).symm.trans hq.2)
      dsimp only at hEq
      rw [dif_pos hp_ne, dif_pos hq_ne] at hEq
      have hsym : s(mkVertex p.1 p.2 hp_ne, rev (mkVertex p.1 p.2 hp_ne)) =
          s(mkVertex q.1 q.2 hq_ne, rev (mkVertex q.1 q.2 hq_ne)) :=
        congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hpair : (p.1, p.2) = (q.1, q.2) := congrArg Subtype.val h1
        exact Prod.ext (Prod.mk.inj hpair).1 (Prod.mk.inj hpair).2
      · have hpair : (p.1, p.2) = (q.2, q.1) := congrArg Subtype.val h1
        have hp1q2 : p.1 = q.2 := (Prod.mk.inj hpair).1
        rw [hp1q2] at hp
        exact Bool.noConfusion (hp.1.symm.trans hq.2)
  exact hprod.trans hmap

/-- Each nonconstant vertex cut of the truncated tetrahedron has a minimum of 3 edges (`h3g`). -/
theorem cut_ge_three :
    ∀ z : Vertex → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥graph.edgeSet =>
        ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v).card := by
  intro z hz
  change 3 ≤ (cutEdges z).card
  let S : Finset (Fin 4) := univ.filter (IsSplit z)
  by_cases h0 : S.card = 0
  · have hnone : ∀ i : Fin 4, ¬ IsSplit z i := by
      intro i hi
      have hmem : i ∈ S := by simp [S, hi]
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.not_mem_empty _ hmem
    exact three_le_card_cutEdges_of_no_split z hnone hz
  · by_cases h1 : S.card = 1
    · obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp h1
      have hsi : IsSplit z i := by
        have hmem : i ∈ S := by simp [hiS]
        simpa [S] using hmem
      have hother : ∀ j : Fin 4, j ≠ i → ¬ IsSplit z j := by
        intro j hji hsj
        have hmem : j ∈ S := by simp [S, hsj]
        rw [hiS, Finset.mem_singleton] at hmem
        exact hji hmem
      have hint := two_le_card_intCut_of_isSplit z hsi
      have hext : 1 ≤ (extCut z).card :=
        Finset.card_pos.mpr (extCut_nonempty_of_unique_split z hsi hother)
      have hunion : intCut z i ∪ extCut z ⊆ cutEdges z :=
        Finset.union_subset (intCut_subset_cutEdges z i) (extCut_subset_cutEdges z)
      calc
        3 ≤ (intCut z i).card + (extCut z).card := by omega
        _ = (intCut z i ∪ extCut z).card :=
          (Finset.card_union_of_disjoint (disjoint_intCut_extCut z i)).symm
        _ ≤ (cutEdges z).card := Finset.card_le_card hunion
    · have h2 : 1 < S.card := by omega
      obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp h2
      have hsi : IsSplit z i := by simpa [S] using hiS
      have hsj : IsSplit z j := by simpa [S] using hjS
      have hi2 := two_le_card_intCut_of_isSplit z hsi
      have hj2 := two_le_card_intCut_of_isSplit z hsj
      have hunion : intCut z i ∪ intCut z j ⊆ cutEdges z :=
        Finset.union_subset (intCut_subset_cutEdges z i) (intCut_subset_cutEdges z j)
      calc
        3 ≤ (intCut z i).card + (intCut z j).card := by omega
        _ = (intCut z i ∪ intCut z j).card :=
          (Finset.card_union_of_disjoint (disjoint_intCut_of_ne z hij)).symm
        _ ≤ (cutEdges z).card := Finset.card_le_card hunion

/-!
## No 4-cycle, triangles, failure of `h4g`, and `ClearRoot`
-/

/-- The truncated tetrahedron has no 4-cycle (`hfour`). -/
theorem no_four_cycle :
    ∀ a b c d : Vertex,
      graph.Adj a b → graph.Adj b c → graph.Adj c d → graph.Adj d a →
      a ≠ c → b ≠ d → False := by
  intro a b c d hab hbc hcd hda hac hbd
  rcases hab with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ <;>
    rcases hbc with ⟨hbc1, hbc2⟩ | ⟨hbc1, hbc2⟩ <;>
    rcases hcd with ⟨hcd1, hcd2⟩ | ⟨hcd1, hcd2⟩ <;>
    rcases hda with ⟨hda1, hda2⟩ | ⟨hda1, hda2⟩
  · -- Four internal edges put 4 different vertices inside one 3-vertex triangle.
    have h1ab : a.1.1 = b.1.1 := hab1
    have h1bc : b.1.1 = c.1.1 := hbc1
    have h1cd : c.1.1 = d.1.1 := hcd1
    have h2ac : a.1.2 ≠ c.1.2 := fun h => hac (vertex_ext (h1ab.trans h1bc) h)
    have h2bd : b.1.2 ≠ d.1.2 := fun h => hbd (vertex_ext (h1bc.trans h1cd) h)
    have ha : a.1.2 ≠ a.1.1 := a.2.symm
    have hb : b.1.2 ≠ a.1.1 := h1ab ▸ b.2.symm
    have hc : c.1.2 ≠ a.1.1 := (h1ab.trans h1bc) ▸ c.2.symm
    have hd : d.1.2 ≠ a.1.1 := (h1ab.trans (h1bc.trans h1cd)) ▸ d.2.symm
    have ha_lt := a.1.1.isLt
    have ha2_lt := a.1.2.isLt
    have hb2_lt := b.1.2.isLt
    have hc2_lt := c.1.2.isLt
    have hd2_lt := d.1.2.isLt
    have hne : ∀ {x y : Fin 4}, x ≠ y → x.val ≠ y.val := fun h hv => h (Fin.ext hv)
    have := hne ha; have := hne hb; have := hne hc; have := hne hd
    have := hne hab2; have := hne hbc2; have := hne hcd2; have := hne hda2
    have := hne h2ac; have := hne h2bd
    omega
  · exact d.2 (hda2.trans (hab1.trans (hbc1.trans hcd1))).symm
  · exact c.2 (hcd2.trans (hda1.trans (hab1.trans hbc1))).symm
  · exact hac (vertex_ext (hcd1.trans hda2) (hcd2.trans hda1)).symm
  · exact b.2 (hbc2.trans (hcd1.trans (hda1.trans hab1))).symm
  · exact hcd2 (hbc1.symm.trans (hab1.symm.trans hda2.symm))
  · exact hbd (vertex_ext (hbc1.trans hcd2) (hbc2.trans hcd1))
  · exact hbd (vertex_ext (hbc1.trans hcd2) (hbc2.trans hcd1))
  · exact a.2 (hab2.trans (hbc1.trans (hcd1.trans hda1))).symm
  · exact hbd (vertex_ext (hda1.trans hab2) (hda2.trans hab1)).symm
  · exact hda2 (hcd1.symm.trans (hbc1.symm.trans hab2.symm))
  · exact hbd (vertex_ext (hda1.trans hab2) (hda2.trans hab1)).symm
  · exact hac (vertex_ext (hab1.trans hbc2) (hab2.trans hbc1))
  · exact hac (vertex_ext (hab1.trans hbc2) (hab2.trans hbc1))
  · exact hac (vertex_ext (hab1.trans hbc2) (hab2.trans hbc1))
  · exact hac (vertex_ext (hab1.trans hbc2) (hab2.trans hbc1))

/-- Vertex `(0, 1)` in triangle `0`. -/
def v01 : Vertex := mkVertex 0 1 (by decide)
/-- Vertex `(0, 2)` in triangle `0`. -/
def v02 : Vertex := mkVertex 0 2 (by decide)
/-- Vertex `(0, 3)` in triangle `0`. -/
def v03 : Vertex := mkVertex 0 3 (by decide)
/-- Vertex `(1, 0)` in triangle `1`. -/
def v10 : Vertex := mkVertex 1 0 (by decide)

/-- The three vertices of triangle `0` form a triangle in `graph`. -/
theorem triangle_zero :
    graph.Adj v01 v02 ∧ graph.Adj v02 v03 ∧ graph.Adj v03 v01 :=
  ⟨Or.inl ⟨rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩⟩

/-- The truncated tetrahedron has a triangle. -/
theorem exists_triangle :
    ∃ a b c : Vertex, graph.Adj a b ∧ graph.Adj b c ∧ graph.Adj c a :=
  ⟨v01, v02, v03, triangle_zero⟩

/-- The global triangle-free condition `htri` is false on the truncated tetrahedron. -/
theorem not_triangle_free :
    ¬ (∀ a b c : Vertex, graph.Adj a b → graph.Adj b c → graph.Adj c a → False) := by
  intro htri
  exact htri v01 v02 v03 triangle_zero.1 triangle_zero.2.1 triangle_zero.2.2

/-- The nontrivial 4-edge-cut condition `h4g` is false on the cut around triangle `0`. -/
theorem not_nontrivial_four_cut :
    ¬ (∀ z : Vertex → Bool,
      (∃ u v : Vertex, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : Vertex, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥graph.edgeSet =>
        ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v).card) := by
  intro h4g
  let z : Vertex → Bool := fun u => decide (u.1.1 = 0)
  have ht2 : ∃ u v : Vertex, z u = true ∧ z v = true ∧ u ≠ v :=
    ⟨v01, v02, by decide, by decide, by decide⟩
  have hf2 : ∃ u v : Vertex, z u = false ∧ z v = false ∧ u ≠ v :=
    ⟨v10, mkVertex 2 0 (by decide), by decide, by decide, by decide⟩
  have hge4 := h4g z ht2 hf2
  have hsub :
      (univ.filter fun e : ↥graph.edgeSet => ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v) ⊆
        {extEdge v01, extEdge v02, extEdge v03} := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    rcases he with ⟨u, v, huv, hne⟩
    have hadj : graph.Adj u v := graph.mem_edgeSet.mp (huv ▸ e.2)
    have hdiff : u.1.1 ≠ v.1.1 := by
      intro hsame
      apply hne
      simp [z, hsame]
    have hv : v = rev u := eq_rev_of_adj_ne_fst hadj hdiff
    subst hv
    have hor : u.1.1 = 0 ∨ u.1.2 = 0 := by
      by_contra h
      push_neg at h
      apply hne
      simp [z, h.1, h.2]
    rcases hor with hu0 | hu2
    · have hcase : u = v01 ∨ u = v02 ∨ u = v03 := by
        rcases u with ⟨⟨i, j⟩, hij⟩
        simp only at hu0
        subst hu0
        fin_cases j
        · exact (hij rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hcase with rfl | rfl | rfl <;>
        · simp only [mem_insert, mem_singleton]
          try (left; exact Subtype.ext huv)
          try (right; left; exact Subtype.ext huv)
          try (right; right; exact Subtype.ext huv)
    · have hcase : rev u = v01 ∨ rev u = v02 ∨ rev u = v03 := by
        rcases u with ⟨⟨i, j⟩, hij⟩
        simp only at hu2
        subst hu2
        fin_cases i
        · exact (hij rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have he' : e.1 = s(rev u, rev (rev u)) := by
        rw [rev_rev, Sym2.eq_swap]
        exact huv
      rcases hcase with h | h | h <;> rw [h] at he' <;>
        · simp only [mem_insert, mem_singleton]
          try (left; exact Subtype.ext he')
          try (right; left; exact Subtype.ext he')
          try (right; right; exact Subtype.ext he')
  have hle3 :
      (univ.filter fun e : ↥graph.edgeSet => ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v).card ≤ 3 := by
    calc
      (univ.filter fun e : ↥graph.edgeSet => ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v).card
          ≤ ({extEdge v01, extEdge v02, extEdge v03} : Finset ↥graph.edgeSet).card :=
        Finset.card_le_card hsub
      _ ≤ 3 := by
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
  omega

/-- Each external edge between two triangles obeys `ClearRoot`. -/
theorem clearRoot_extEdge (u : Vertex) : ClearRoot graph (extEdge u) := by
  intro x y a b hr hxa hay hyb hbx
  have hxy : y = rev x := by
    rcases Sym2.eq_iff.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (rev_rev u).symm
  subst hxy
  have hxa_int : x.1.1 = a.1.1 ∧ x.1.2 ≠ a.1.2 := by
    rcases hxa with h | ⟨h1, h2⟩
    · exact h
    · exact (hay (vertex_ext h2.symm h1.symm)).elim
  have hyb_int : (rev x).1.1 = b.1.1 ∧ (rev x).1.2 ≠ b.1.2 := by
    rcases hyb with h | ⟨h1, h2⟩
    · exact h
    · exact (hbx (vertex_ext h2.symm h1.symm)).elim
  constructor
  · intro hab
    subst hab
    exact x.2 (hxa_int.1.trans hyb_int.1.symm)
  · intro hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact x.2 (hxa_int.1.trans (h1.trans hyb_int.1.symm))
    · exact hxa_int.2 (hyb_int.1.trans h2.symm)

/-- The specified root edge between triangle `0` and triangle `1`. -/
def rootEdge : ↥graph.edgeSet :=
  extEdge v01

/-- The specified root edge obeys `ClearRoot`. -/
theorem clearRoot_rootEdge : ClearRoot graph rootEdge :=
  clearRoot_extEdge v01

/-- Triangle `0` meets the endpoint `v01` of `rootEdge`. -/
theorem root_endpoint_in_triangle :
    v01 ∈ rootEdge.val ∧ graph.Adj v01 v02 ∧ graph.Adj v02 v03 ∧ graph.Adj v03 v01 :=
  ⟨Sym2.mem_mk_left v01 (rev v01), triangle_zero⟩

/-- `RootShortFree` is false at `rootEdge` for each dart bijection, because triangle `0` meets `v01`. -/
theorem not_rootShortFree_rootEdge
    (d : (↥graph.edgeSet × Bool) ≃ graph.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm) :
    ¬ RootShortFree d rootEdge := by
  intro hshort
  let e23 : ↥graph.edgeSet := ⟨s(v02, v03), graph.mem_edgeSet.mpr triangle_zero.2.1⟩
  have he23_ne : e23 ≠ rootEdge := by
    intro h
    have hsym : s(v02, v03) = s(v01, rev v01) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd h1 (by decide)
  obtain ⟨b, hb⟩ := hshort e23 he23_ne
  have hmem_b : (d (e23, b)).fst ∈ s(v02, v03) := by
    change (d (e23, b)).fst ∈ e23.1
    rw [← he (e23, b)]
    exact Sym2.mem_mk_left _ _
  have hroot_c : ∃ c : Bool, (d (rootEdge, c)).fst = v01 := by
    have h := he (rootEdge, false)
    have hmem : v01 ∈ (d (rootEdge, false)).edge := by
      rw [h]
      exact Sym2.mem_mk_left v01 (rev v01)
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · exact ⟨false, h1.symm⟩
    · refine ⟨true, ?_⟩
      have hsym : d (rootEdge, true) = (d (rootEdge, false)).symm := by
        simpa using ht (rootEdge, false)
      rw [hsym]
      exact h2.symm
  obtain ⟨c, hc⟩ := hroot_c
  have hdart_to_v01 : ∀ w : Vertex, graph.Adj w v01 → w = v02 ∨ w = v03 →
      ∃ p : ↥graph.edgeSet × Bool,
        (d p).fst = w ∧ (d p).snd = v01 ∧ p.1 ≠ e23 ∧ p.1 ≠ rootEdge := by
    intro w hadj hw
    let dt : graph.Dart := ⟨(w, v01), hadj⟩
    let p : ↥graph.edgeSet × Bool := d.symm dt
    have hdp : d p = dt := d.apply_symm_apply dt
    have hfst : (d p).fst = w := by rw [hdp]
    have hsnd : (d p).snd = v01 := by rw [hdp]
    have hp_edge : p.1.val = s(w, v01) := by
      rw [← he p, hdp]
      rfl
    have hpe23 : p.1 ≠ e23 := by
      intro hEq
      have hsym : s(w, v01) = s(v02, v03) := hp_edge.symm.trans (congrArg Subtype.val hEq)
      rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        exact absurd h2 (by decide)
    have hproot : p.1 ≠ rootEdge := by
      intro hEq
      have hsym : s(w, v01) = s(v01, rev v01) := hp_edge.symm.trans (congrArg Subtype.val hEq)
      rcases hw with rfl | rfl <;>
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd h1 (by decide)
    exact ⟨p, hfst, hsnd, hpe23, hproot⟩
  rcases Sym2.mem_iff.mp hmem_b with h2 | h3
  · obtain ⟨p, hfst, hsnd, hpe23, hproot⟩ :=
      hdart_to_v01 v02 triangle_zero.1.symm (Or.inl rfl)
    exact (hb c p (hfst.trans h2.symm) hpe23 hproot).2 (hsnd.trans hc.symm)
  · obtain ⟨p, hfst, hsnd, hpe23, hproot⟩ :=
      hdart_to_v01 v03 triangle_zero.2.2 (Or.inr rfl)
    exact (hb c p (hfst.trans h3.symm) hpe23 hproot).2 (hsnd.trans hc.symm)

/-!
## Instantiation of `exists_cubic_darts` and `cubic_connector`
-/

/-- The truncated tetrahedron has a cubic dart bijection and vertex rotation. -/
theorem exists_dart_rotation :
    ∃ (d : (↥graph.edgeSet × Bool) ≃ graph.Dart)
      (R : Equiv.Perm (↥graph.edgeSet × Bool)),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      (∀ p, p.1 ≠ (R p).1) ∧
      (∀ p, R (R (R p)) = p) ∧
      Simple R ∧
      ∀ p q, Same R p q ↔ (d p).fst = (d q).fst :=
  exists_cubic_darts graph_isRegularOfDegree

/-- The truncated tetrahedron gives a separated cover, a connector, and a regular shore at `rootEdge`. -/
theorem exists_root_connector :
    ∃ (d : (↥graph.edgeSet × Bool) ≃ graph.Dart)
      (R : Equiv.Perm (↥graph.edgeSet × Bool))
      (hR : ∀ p, p.1 ≠ (R p).1)
      (hR3 : ∀ p, R (R (R p)) = p),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      Simple R ∧
      (∀ p q, Same R p q ↔ (d p).fst = (d q).fst) ∧
      SeparatedCover R rootEdge ∧
      ∀ ρ : Child rootEdge → Equiv.Perm (Fin 4),
        Connector (openPorts R rootEdge hR hR3 ρ) (openWire R rootEdge ρ) ∧
        RegularShore (lower (openWire R rootEdge ρ))
          (Prod.fst ∘ openPorts R rootEdge hR hR3 ρ) := by
  obtain ⟨d, R, he, ht, hR, hR3, hsimp, hsame⟩ := exists_dart_rotation
  refine ⟨d, R, hR, hR3, he, ht, hsimp, hsame,
    clear_root_cover d R he ht hR hR3 hsame cut_ge_three rootEdge clearRoot_rootEdge,
    fun ρ => cubic_connector d R he ht hR hR3 hsame cut_ge_three
      rootEdge clearRoot_rootEdge ρ⟩

/-- `hfour` with `hg`, `h3g`, and `hsize` does not give `htri` when `h4g` is absent. -/
theorem hfour_does_not_imply_htri :
    graph.IsRegularOfDegree 3 ∧
    (∀ z : Vertex → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥graph.edgeSet =>
        ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v).card) ∧
    (∀ a b c d : Vertex,
      graph.Adj a b → graph.Adj b c → graph.Adj c d → graph.Adj d a →
      a ≠ c → b ≠ d → False) ∧
    3 < Fintype.card ↥graph.edgeSet ∧
    ¬ (∀ a b c : Vertex, graph.Adj a b → graph.Adj b c → graph.Adj c a → False) ∧
    ¬ (∀ z : Vertex → Bool,
      (∃ u v : Vertex, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : Vertex, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥graph.edgeSet =>
        ∃ u v : Vertex, e.1 = s(u, v) ∧ z u ≠ z v).card) :=
  ⟨graph_isRegularOfDegree, cut_ge_three, no_four_cycle, three_lt_card_edgeSet,
    not_triangle_free, not_nontrivial_four_cut⟩

/-- `ClearRoot graph rootEdge` holds and a triangle meets an endpoint of `rootEdge`. -/
theorem clearRoot_with_endpoint_triangle :
    ClearRoot graph rootEdge ∧
    ∃ x y a b : Vertex,
      rootEdge.val = s(x, y) ∧
      graph.Adj x a ∧ graph.Adj a b ∧ graph.Adj b x :=
  ⟨clearRoot_rootEdge, v01, rev v01, v02, v03, rfl,
    triangle_zero.1, triangle_zero.2.1, triangle_zero.2.2⟩

#print axioms graph_isRegularOfDegree
#print axioms card_vertex
#print axioms card_edgeSet
#print axioms card_incidenceFinset
#print axioms card_out_darts
#print axioms card_darts
#print axioms cut_ge_three
#print axioms no_four_cycle
#print axioms exists_triangle
#print axioms not_triangle_free
#print axioms not_nontrivial_four_cut
#print axioms clearRoot_extEdge
#print axioms clearRoot_rootEdge
#print axioms root_endpoint_in_triangle
#print axioms not_rootShortFree_rootEdge
#print axioms hfour_does_not_imply_htri
#print axioms clearRoot_with_endpoint_triangle
#print axioms exists_dart_rotation
#print axioms exists_root_connector

end
end CutParityLaw.Triangles.TruncatedTetrahedron
