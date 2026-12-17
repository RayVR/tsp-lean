import CappedRails
import SelectedCutTours
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
Horizontal interval use and lane changes cover a three-rail tour.
-/

namespace StripGap

open Finset TSPRealTours SelectedCutTours SimpleGraph

noncomputable section

/-- A path arc on lane `i` straddles the unit interval from `x` to `x+1`. -/
def used {h : ℕ} (a : CappedRails.City h) (l : List (CappedRails.City h))
    (z : CappedRails.City h) (i : Fin 3) (x : Fin h) : Bool :=
  decide (∃ e ∈ arcs a l z,
    e.1.1 = i ∧ e.2.1 = i ∧
    min e.1.2.val e.2.2.val ≤ x.val ∧
    x.val + 1 ≤ max e.1.2.val e.2.2.val)

/-- The number of path arcs that change lanes. -/
def changes {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) : ℕ :=
  ((arcs a l z).filter fun e ↦ e.1.1 ≠ e.2.1).length

private def horizontalEdges {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    Finset (Sym2 (CappedRails.City h)) :=
  (((univ : Finset (Fin h)) ×ˢ (univ : Finset (Fin 3))).filter
      fun xi ↦ used a l z xi.2 xi.1).image fun xi ↦
        s((xi.2, xi.1.castSucc), (xi.2, xi.1.succ))

private def changeEdges {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    Finset (Sym2 (CappedRails.City h)) :=
  (((arcs a l z).filter fun e ↦ e.1.1 ≠ e.2.1).map
    fun e ↦ s(e.1, e.2)).toFinset

private def edges {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    Finset (Sym2 (CappedRails.City h)) :=
  horizontalEdges a l z ∪ changeEdges a l z

private def coverGraph {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    SimpleGraph (CappedRails.City h) :=
  SimpleGraph.fromEdgeSet (edges a l z : Set (Sym2 (CappedRails.City h)))

private theorem horizontal_card_le {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    (horizontalEdges a l z).card ≤
      ∑ x : Fin h, ∑ i : Fin 3, if used a l z i x then 1 else 0 := by
  calc
    (horizontalEdges a l z).card ≤
        ((((univ : Finset (Fin h)) ×ˢ (univ : Finset (Fin 3))).filter
          fun xi ↦ used a l z xi.2 xi.1)).card := card_image_le
    _ = ∑ x : Fin h, ∑ i : Fin 3, if used a l z i x then 1 else 0 := by
      simp only [card_filter, card_product, sum_product]

private theorem change_card_le {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    (changeEdges a l z).card ≤ changes a l z := by
  unfold changeEdges changes
  simpa using List.toFinset_card_le
    (((arcs a l z).filter fun e ↦ e.1.1 ≠ e.2.1).map fun e ↦ s(e.1, e.2))

private theorem edges_card_le {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    (edges a l z).card ≤
      (∑ x : Fin h, ∑ i : Fin 3, if used a l z i x then 1 else 0) +
        changes a l z := by
  exact (card_union_le _ _).trans (Nat.add_le_add
    (horizontal_card_le a l z) (change_card_le a l z))

private theorem horizontal_adj {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h)
    (i : Fin 3) (x : Fin h) (hx : used a l z i x = true) :
    (coverGraph a l z).Adj (i, x.castSucc) (i, x.succ) := by
  rw [coverGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · change s((i, x.castSucc), (i, x.succ)) ∈ edges a l z
    apply mem_union_left
    unfold horizontalEdges
    apply mem_image.mpr
    refine ⟨(x, i), ?_, rfl⟩
    simp [hx]
  · intro heq
    have hp := congrArg (fun v : CappedRails.City h ↦ v.2.val) heq
    simp at hp

private theorem change_adj {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h)
    {u v : CappedRails.City h} (huv : (u, v) ∈ arcs a l z)
    (hlane : u.1 ≠ v.1) : (coverGraph a l z).Adj u v := by
  rw [coverGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · change s(u, v) ∈ edges a l z
    apply mem_union_right
    unfold changeEdges
    rw [List.mem_toFinset]
    apply List.mem_map.mpr
    exact ⟨(u, v), List.mem_filter.mpr ⟨huv, by simpa using hlane⟩, rfl⟩
  · intro huv'
    exact hlane (congrArg (fun x : CappedRails.City h ↦ x.1) huv')

private theorem interval_reachable {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h)
    (i : Fin 3) (p q : Fin (h + 1))
    (hall : ∀ x : Fin h,
      min p.val q.val ≤ x.val → x.val < max p.val q.val →
        used a l z i x = true) :
    (coverGraph a l z).Reachable (i, p) (i, q) := by
  let lo := min p.val q.val
  let hi := max p.val q.val
  let d := hi - lo
  have hlohi : lo ≤ hi := min_le_max
  have hh : hi ≤ h := by
    dsimp only [hi]
    exact max_le (by omega) (by omega)
  let F : Fin (d + 1) → CappedRails.City h := fun k ↦
    (i, ⟨lo + k.val, by dsimp only [d]; omega⟩)
  let φ : SimpleGraph.pathGraph (d + 1) →g coverGraph a l z := {
    toFun := F
    map_rel' := by
      intro u v huv
      rw [SimpleGraph.pathGraph_adj] at huv
      rcases huv with huv | huv
      · let x : Fin h := ⟨lo + u.val, by dsimp only [d] at v; omega⟩
        have hx : used a l z i x = true := hall x (by simp [x, lo]) (by
          dsimp only [x, d] at huv ⊢
          omega)
        have hadj := horizontal_adj a l z i x hx
        have hu : (i, x.castSucc) = F u := by
          exact Prod.ext rfl (Fin.ext (by simp [x, F]))
        have hv : (i, x.succ) = F v := by
          refine Prod.ext rfl ?_
          apply Fin.ext
          simp only [x, F, Fin.val_succ]
          omega
        simpa [hu, hv] using hadj
      · let x : Fin h := ⟨lo + v.val, by dsimp only [d] at u; omega⟩
        have hx : used a l z i x = true := hall x (by simp [x, lo]) (by
          dsimp only [x, d] at huv ⊢
          omega)
        have hadj := (horizontal_adj a l z i x hx).symm
        have hv : (i, x.castSucc) = F v := by
          exact Prod.ext rfl (Fin.ext (by simp [x, F]))
        have hu : (i, x.succ) = F u := by
          refine Prod.ext rfl ?_
          apply Fin.ext
          simp only [x, F, Fin.val_succ]
          omega
        simpa [hu, hv] using hadj }
  have hr := (SimpleGraph.pathGraph_connected d) (0 : Fin (d + 1)) (Fin.last d)
  have hmapped := hr.map φ
  have hends :
      (coverGraph a l z).Reachable (i, ⟨lo, by omega⟩) (i, ⟨hi, by omega⟩) := by
    have hzero : φ (0 : Fin (d + 1)) = (i, ⟨lo, by omega⟩) := by
      change F 0 = _
      exact Prod.ext rfl (Fin.ext (by simp [F]))
    have hlast : φ (Fin.last d) = (i, ⟨hi, by omega⟩) := by
      change F (Fin.last d) = _
      refine Prod.ext rfl (Fin.ext ?_)
      change lo + d = hi
      simp [d, Nat.add_sub_of_le hlohi]
    rw [hzero, hlast] at hmapped
    exact hmapped
  rcases le_total p.val q.val with hpq | hqp
  · simpa [lo, hi, min_eq_left hpq, max_eq_right hpq] using hends
  · simpa [lo, hi, min_eq_right hqp, max_eq_left hqp] using hends.symm

private theorem arc_reachable {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h)
    {u v : CappedRails.City h} (huv : (u, v) ∈ arcs a l z) :
    (coverGraph a l z).Reachable u v := by
  by_cases hlane : u.1 = v.1
  · have hall : ∀ x : Fin h,
        min u.2.val v.2.val ≤ x.val → x.val < max u.2.val v.2.val →
          used a l z u.1 x = true := by
      intro x hlo hhi
      simp only [used, decide_eq_true_eq]
      exact ⟨(u, v), huv, rfl, hlane.symm, hlo, hhi⟩
    have hr := interval_reachable a l z u.1 u.2 v.2 hall
    change (coverGraph a l z).Reachable (u.1, u.2) (v.1, v.2)
    rw [← hlane]
    exact hr
  · exact (change_adj a l z huv hlane).reachable

private theorem list_reachable {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h)) (z : CappedRails.City h) :
    ∀ v ∈ a :: l, (coverGraph a l z).Reachable a v := by
  intro v hv
  induction l generalizing a with
  | nil =>
      simp only [List.mem_singleton] at hv
      subst v
      apply Reachable.refl
  | cons b l ih =>
      rw [List.mem_cons] at hv
      rcases hv with rfl | hv
      · apply Reachable.refl
      · have hab : (coverGraph a (b :: l) z).Reachable a b :=
          arc_reachable a (b :: l) z (by simp)
        have htail : ∀ e ∈ arcs b l z, e ∈ arcs a (b :: l) z := by
          intro e he
          simp only [arcs_cons, List.mem_cons]
          exact Or.inr he
        have hsub : coverGraph b l z ≤ coverGraph a (b :: l) z := by
          intro x y hxy
          rw [coverGraph, SimpleGraph.fromEdgeSet_adj] at hxy ⊢
          rcases hxy with ⟨hmem, hne⟩
          refine ⟨?_, hne⟩
          change s(x, y) ∈ edges b l z at hmem
          change s(x, y) ∈ edges a (b :: l) z
          unfold edges at hmem ⊢
          rw [mem_union] at hmem ⊢
          rcases hmem with hhorizontal | hchange
          · apply Or.inl
            unfold horizontalEdges at hhorizontal ⊢
            rw [mem_image] at hhorizontal ⊢
            obtain ⟨xi, hxi, heq⟩ := hhorizontal
            refine ⟨xi, ?_, heq⟩
            rw [mem_filter] at hxi ⊢
            refine ⟨hxi.1, ?_⟩
            have hused := hxi.2
            simp only [used, decide_eq_true_eq] at hused ⊢
            obtain ⟨e, he, hs⟩ := hused
            exact ⟨e, htail e he, hs⟩
          · apply Or.inr
            unfold changeEdges at hchange ⊢
            rw [List.mem_toFinset] at hchange ⊢
            obtain ⟨e, he, heq⟩ := List.mem_map.mp hchange
            exact List.mem_map.mpr ⟨e, List.mem_filter.mpr
              ⟨htail e (List.mem_filter.mp he).1, (List.mem_filter.mp he).2⟩, heq⟩
        exact hab.trans ((ih b hv).mono hsub)

/-- The horizontal intervals and lane changes span all cities. -/
theorem coverage_bound {h : ℕ} (a : CappedRails.City h)
    (l : List (CappedRails.City h))
    (hcover : ∀ v : CappedRails.City h, v ∈ a :: l) :
    3 * h + 2 ≤
      (∑ x : Fin h, ∑ i : Fin 3, if used a l a i x then 1 else 0) +
        changes a l a := by
  let G := coverGraph a l a
  have hconnected : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨a, fun v ↦ list_reachable a l a v (hcover v)⟩
  have htree := hconnected.card_vert_le_card_edgeSet_add_one
  letI : Fintype G.edgeSet := G.edgeSet.toFinite.fintype
  have hedge : G.edgeFinset ⊆ edges a l a := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    change e ∈ (SimpleGraph.fromEdgeSet
      (edges a l a : Set (Sym2 (CappedRails.City h)))).edgeSet at he
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff] at he
    exact he.1
  have hedgecard : G.edgeFinset.card ≤ (edges a l a).card := card_le_card hedge
  have htree' : Fintype.card (CappedRails.City h) ≤ G.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using htree
  have hcovercard : 3 * h + 2 ≤ (edges a l a).card := by
    have hcity : Fintype.card (CappedRails.City h) = 3 * (h + 1) := by
      simp [CappedRails.City]
    rw [hcity] at htree'
    omega
  exact hcovercard.trans (edges_card_le a l a)

#print axioms used
#print axioms changes
#print axioms coverage_bound

end

end StripGap
