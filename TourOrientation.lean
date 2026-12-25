import CapOrientation

/-!
# A single orientation and the connected parity cuts

Choose the orientation after the input and before the metric. At any fixed
path length of two or more, success on one orientation gives the ordinary
connected parity cuts on the contracted graph. No limit in the length is necessary.
-/

namespace FractionalCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One orientation of the edge copies of `2x` stays strongly connected
after each vertex deletion and gives a projection in the tour hull. -/
def HasTourOrientation (x : V → V → ℝ) : Prop :=
  ∃ (a : V) (f g : V → V),
    (∀ v, v ≠ f v ∧ v ≠ g v ∧ f v ≠ g v) ∧
    (∀ v, (univ.filter fun i => f i = v).card + (univ.filter fun i => g i = v).card = 2) ∧
    (∀ r (S : Finset V), S.Nonempty → S ⊂ univ.erase r →
      ∃ i ∈ S, (f i ∉ S ∧ f i ≠ r) ∨ (g i ∉ S ∧ g i ≠ r)) ∧
    (∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      (∑ i, (c i (f i) + c i (g i))) = 2 * objective c x) ∧
    used (directedTriples f g) ∈ convexHull ℝ (TourHull.points a)

omit [Fintype V] in
theorem triples_of_pairs {f g a b : V → V} (he : ∀ v, s(f v,g v) = s(a v,b v)) :
    directedTriples f g = directedTriples a b := by
  have ht : directedTurns f g = directedTurns a b := by
    funext v x y
    rcases Sym2.eq_iff.mp (he v) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [directedTurns,directedTurns,h₁,h₂]
    rw [directedTurns,directedTurns,h₁,h₂]
    exact if_congr or_comm rfl rfl
  rw [directedTriples,directedTriples,ht]

end FractionalCuts

namespace RailBridge.Subdivision.Triangles

open Finset FractionalCuts CutObjectives

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I (n+2)} {x : City I (n+2) → City I (n+2) → ℝ}

/-- The canonical orientation gives the precise table in the tour test. -/
theorem in_hull_iff_directed (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x) :
    InHull R n ↔ ∃ a, used (directedTriples (rise (n := n) R) (fall R)) ∈
      convexHull ℝ (TourHull.points a) := by
  obtain ⟨m,hm,_,hi,ho,_⟩ := rail_triples hR hx hv
  constructor
  · rintro ⟨a,U,_,hu,_,he,hh⟩
    have heq : used (directedTriples (rise (n := n) R) (fall R)) = used U := by
      funext i j
      have hc := (ho (edgeInd i j) (edgeInd_symm i j)).trans
        (he (edgeInd i j) (edgeInd_symm i j)).symm
      rw [objective_edge_value hm.symmetric,objective_edge_value hu.symmetric] at hc
      linarith
    exact ⟨a,by rw [heq]; exact hh⟩
  rintro ⟨a,hh⟩
  exact ⟨a,_,m,hm,hi,ho,hh⟩

/-- A rotation with a tour mixture gives one successful orientation. -/
theorem orientation_of_hull (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x) (h : InHull R n) :
    HasTourOrientation x := by
  obtain ⟨a,ha⟩ := (in_hull_iff_directed hR hx hv).mp h
  obtain ⟨hd,he⟩ := exits_of_mutual hx (rise R) (fall R) (arm_cost hv) (mutual_neighbor R)
  exact ⟨a,_,_,rise_fall_distinct hR,hd,he,arm_cost hv,ha⟩

/-- At a single length, one successful orientation suffices. The selected
directions can differ from the input rotation. -/
theorem cover_of_orientation (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : Value r R x) (h : HasTourOrientation x) :
    ConnectedParityCut (fun p => (p.1,(R p).1)) := by
  obtain ⟨a,f,g,hd,_,_,ha,ht⟩ := h
  obtain ⟨S,hS,hv',hs,he⟩ := orientation_rotation hR hv (fun i => (hd i).2.2) ha
  rw [triples_of_pairs he] at ht
  have hp := cover_of_hull hS ((in_hull_iff_directed hS hx hv').mpr ⟨a,ht⟩)
  obtain ⟨k,hk,hc⟩ := connected_parity_cut_iff.mp hp
  exact connected_parity_cut_iff.mpr ⟨k,hk,cover_of_sums hs hc⟩

#print axioms in_hull_iff_directed
#print axioms orientation_of_hull
#print axioms cover_of_orientation

end RailBridge.Subdivision.Triangles
