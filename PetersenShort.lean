import CycleSquare
import PetersenTours
import RailCutWeight

/-!
# Three walks on the shortest Petersen expansion

Three explicit closed walks fit below four times the uniform rail point.
-/

namespace Petersen.Short

open Finset FractionalCuts RailBridge.Subdivision SelectedCutTours
open TourCertificate RailBridge RailMixture

noncomputable section

abbrev Vertex := RailBridge.Subdivision.City Petersen.Edge 1

private def c (e : Petersen.Edge) (b : Bool) : Vertex := tip 1 (e, b)

def root : Vertex := c 0 false

def walk : Fin 3 → List Vertex
  | 0 =>
      [c 4 true, c 5 false, c 5 true, c 10 false, c 13 true, c 13 false,
       c 11 true, c 11 false, c 6 true, c 14 true, c 14 false, c 12 true,
       c 9 true, c 9 false, c 4 false, c 4 true, c 4 false, c 3 true,
       c 3 false, c 8 false, c 8 true, c 8 false, c 2 true, c 2 false,
       c 7 false, c 7 true, c 12 false, c 10 true, c 7 true, c 7 false,
       c 1 true, c 1 false, c 6 false, c 0 true]
  | 1 =>
      [c 5 false, c 4 true, c 4 false, c 9 false, c 3 true, c 3 false,
       c 2 true, c 2 false, c 1 true, c 7 false, c 7 true, c 12 false,
       c 12 true, c 9 true, c 14 false, c 14 true, c 11 false, c 11 true,
       c 13 false, c 13 true, c 10 false, c 10 true, c 10 false, c 5 true,
       c 5 false, c 5 true, c 13 true, c 13 false, c 8 true, c 8 false,
       c 8 true, c 11 true, c 11 false, c 6 true, c 6 false, c 1 false,
       c 1 true, c 1 false, c 0 true]
  | 2 =>
      [c 4 true, c 4 false, c 3 true, c 9 false, c 9 true, c 14 false,
       c 12 true, c 12 false, c 10 true, c 10 false, c 10 true, c 7 true,
       c 7 false, c 2 false, c 2 true, c 8 false, c 3 false, c 2 true,
       c 2 false, c 1 true, c 1 false, c 0 true, c 6 false, c 6 true,
       c 14 true, c 11 false, c 11 true, c 8 true, c 13 false, c 13 true,
       c 5 true, c 5 false]

/-- The multiplicity of an undirected edge in one explicit walk. -/
def count (j : Fin 3) (u v : Vertex) : ℕ :=
  pathEdgeCount u v root (walk j) root

def isRail (u v : Vertex) : Bool := u.1 = v.1 && u.2 ≠ v.2

def isCap (u v : Vertex) : Bool :=
  decide (∃ p : Petersen.Port,
    (u = tip 1 p ∧ v = tip 1 (Petersen.rotor p)) ∨
      (v = tip 1 p ∧ u = tip 1 (Petersen.rotor p)))

def capacity (u v : Vertex) : ℕ :=
  if isRail u v then 4 else if isCap u v then 2 else 0

/-- The point has value one on rails and one half on cap edges. -/
def point (u v : Vertex) : ℝ := (capacity u v : ℝ) / 4

private theorem pathEdgeCount_symm {V : Type} [DecidableEq V]
    (u v r z : V) : ∀ l : List V,
    pathEdgeCount u v r l z = pathEdgeCount v u r l z
  | [] => edgeUse_comm u v r z
  | a :: l => by
      simp only [pathEdgeCount]
      rw [edgeUse_comm, pathEdgeCount_symm u v a z l]

theorem count_symm (j : Fin 3) (u v : Vertex) : count j u v = count j v u :=
  pathEdgeCount_symm u v root root (walk j)

private theorem pathEdgeCount_cut {V : Type} [Fintype V] [DecidableEq V]
    (g : V → Bool) (a z : V) : ∀ l : List V,
    (∑ u ∈ univ.filter (fun u ↦ g u = true),
      ∑ v ∈ univ.filter (fun v ↦ g v = false), pathEdgeCount u v a l z) =
        crossing g a l z
  | [] => by simp only [pathEdgeCount, crossing, edgeUse_cut]
  | b :: l => by
      simp only [pathEdgeCount, crossing, sum_add_distrib]
      rw [edgeUse_cut, pathEdgeCount_cut g b z l]

private theorem one_le_crossing_of_mem {V : Type} (g : V → Bool) (a z v : V) :
    ∀ l : List V, (v ∈ l ∨ v = z) → g v ≠ g a → 1 ≤ crossing g a l z
  | [], h, hv => by
      simp only [List.not_mem_nil, false_or] at h
      subst v
      simp only [crossing]
      have hbne : (g a != g z) = true := by
        cases ha : g a <;> cases hz : g z <;> simp_all
      rw [if_pos hbne]
  | b :: l, h, hv => by
      simp only [List.mem_cons] at h
      rw [crossing]
      by_cases hab : g a = g b
      · simp only [hab, bne_self_eq_false, Bool.false_eq_true, if_false, zero_add]
        rcases h with (rfl | h) | hz
        · exact (hv hab.symm).elim
        · exact one_le_crossing_of_mem g b z v l (Or.inl h)
            (fun h' ↦ hv (h'.trans hab.symm))
        · exact one_le_crossing_of_mem g b z v l (Or.inr hz)
            (fun h' ↦ hv (h'.trans hab.symm))
      · have hbne : (g a != g b) = true := by
          cases ha : g a <;> cases hb : g b <;> simp_all
        rw [if_pos hbne]
        omega

private theorem walk_covers (j : Fin 3) (v : Vertex) : v = root ∨ v ∈ walk j := by
  revert j v
  decide +kernel

/-- Each nontrivial cut has positive even weight in each explicit walk. -/
theorem count_cut (j : Fin 3) (g : Vertex → Bool) (hg : PathSubtour.Nonconstant g) :
    2 ≤ (∑ u ∈ univ.filter (fun u ↦ g u = true),
      ∑ v ∈ univ.filter (fun v ↦ g v = false), count j u v) ∧
    Even (∑ u ∈ univ.filter (fun u ↦ g u = true),
      ∑ v ∈ univ.filter (fun v ↦ g v = false), count j u v) := by
  change 2 ≤ (∑ u ∈ univ.filter (fun u ↦ g u = true),
      ∑ v ∈ univ.filter (fun v ↦ g v = false),
        pathEdgeCount u v root (walk j) root) ∧
    Even (∑ u ∈ univ.filter (fun u ↦ g u = true),
      ∑ v ∈ univ.filter (fun v ↦ g v = false),
        pathEdgeCount u v root (walk j) root)
  rw [pathEdgeCount_cut]
  have hclosed := closed_crossing g root (walk j)
  have hpos : 1 ≤ crossing g root (walk j) root := by
    obtain ⟨u, v, huv⟩ := hg
    have hw : ∃ w, g w ≠ g root := by
      by_cases hu : g u = g root
      · exact ⟨v, fun hv ↦ huv (hu.trans hv.symm)⟩
      · exact ⟨u, hu⟩
    obtain ⟨w, hw⟩ := hw
    rcases walk_covers j w with rfl | hmem
    · exact (hw rfl).elim
    exact one_le_crossing_of_mem g root root w (walk j) (Or.inl hmem) hw
  constructor
  · rw [hclosed] at hpos ⊢
    omega
  · refine ⟨up g root (walk j) root, ?_⟩
    omega

private theorem load_nat (u v : Vertex) : ∑ j, count j u v ≤ capacity u v := by
  revert u v
  decide +kernel

private theorem capacity_formula (u v : Vertex) :
    capacity u v =
      4 * (∑ i : Edge, edgeUse u v (i, 0) (i, 1)) +
      2 * ∑ p : Port, edgeUse u v (tip 1 p) (tip 1 (rotor p)) := by
  revert u v
  decide +kernel

theorem point_eq {x : Vertex → Vertex → ℝ} (hx : SubtourFeasible x)
    {r : Vertex} (hv : Value r rotor x) : point = x := by
  funext u v
  rw [← CutObjectives.objective_edge_value hx.symm, hv _ (edgeInd_symm _ _),
    point, capacity_formula]
  have h (i : Edge) : RailMixture.line (edgeInd u v) (rails 1 i) =
      edgeInd u v (i, 0) (i, 1) := by
    rw [rails, line_ofFn, Fin.sum_univ_one]
    rfl
  have hu (a b : Vertex) : (edgeUse u v a b : ℝ) = edgeInd u v a b := by
    simp [edgeInd, edgeUse]
  simp only [h, RailBridge.portSum, portCity_rails, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hu]
  norm_num
  ring

/-- The three walks fit below four times the uniform point. -/
theorem count_load (u v : Vertex) :
    (∑ j, (count j u v : ℝ)) ≤ 4 * point u v := by
  have h := load_nat u v
  have h' : ((∑ j, count j u v : ℕ) : ℝ) ≤ capacity u v := by
    exact_mod_cast h
  calc
    (∑ j, (count j u v : ℝ)) = ((∑ j, count j u v : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    _ ≤ (capacity u v : ℝ) := h'
    _ = 4 * point u v := by
      unfold point
      ring

#print axioms count_cut
#print axioms count_load
#print axioms point_eq

end
end Petersen.Short
