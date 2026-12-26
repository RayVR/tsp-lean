import NetTargets
import LocalAssignment

/-!
# Local assignments in a box and the two four-thirds statements

The reward on a selected arc is R minus its length. The assignment
can omit cities and contain cycles. The lower bound s on the length
of a cycle suffices to pay for one lost arc per cycle.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum

/-- The scales and the size threshold can depend on the denominator. -/
def AssignmentTest (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∃ r s n : ℕ, t ≤ r ∧ t ≤ s ∧
  ∀ (W A : Type) [Fintype W] [DecidableEq W] [Fintype A]
    (u : W → A → ℕ) (y : W → W → ℝ), NetBox d g r s n u y →
    LocalAssignment (fun i j => (boxDist u i j : ℝ)) s ((r : ℝ)*s)
      (4/3 * objective (fun i j => (boxDist u i j : ℝ)) y + Fintype.card W * (r : ℝ))

variable {d : ℕ} {g : ℕ → ℕ}

theorem NetBox.labels_le {W A : Type} [Fintype W] [DecidableEq W] [Fintype A]
    {u : W → A → ℕ} {y : W → W → ℝ} {r s n : ℕ}
    (h : NetBox d g r s n u y) (hr : 0 < r) : s ≤ Fintype.card W := by
  refine le_trans ?_ h.axes
  rw [h.dimension]
  exact (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_self_pow (by decide) _)

/-- A tour can lose all steps of length at least R. -/
theorem PathTest.assignment (H : PathTest (4/3) d) (hd : 0 < d) (g : ℕ → ℕ) :
    AssignmentTest d g := by
  intro t ht
  refine ⟨t,t,0,le_rfl,le_rfl,?_⟩
  intro W A _ _ _ u y h
  obtain ⟨a,l,hl,hc⟩ := H.box_tour hd h.size u h.feasible h.uniform h.bipartite
  exact LocalAssignment.of_tour (h.labels_le (by omega)) hl
    (hc.trans (le_add_of_nonneg_right (by positivity)))

/-- Open the cycles. The allowance per city pays for the lost reward. -/
theorem AssignmentTest.net (H : AssignmentTest d g) : NetCover d g := by
  intro t ht
  obtain ⟨r,s,n,hr,hs,hh⟩ := H t ht
  refine ⟨r,s,n,hr,hs,?_⟩
  intro W A _ _ _ u y h
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by have := h.size; omega)
  obtain ⟨L,hl,he⟩ := (hh W A u y h).paths (fun _ _ => Nat.cast_nonneg _) (δ := (r : ℝ))
    (by positivity) (by rw [mul_comm])
  refine ⟨L,fun v => ⟨v,hl v,?_⟩,he.trans (by linarith)⟩
  have hzero : boxDist u v v ≤ 0 := Finset.sup_le fun a _ => by rw [Nat.dist_self]
  omega

theorem paths_iff_assignment (hd : 0 < d) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    PathTest (4/3) d ↔ AssignmentTest d g :=
  ⟨fun h => h.assignment hd _,fun h => h.net.paths hd hg⟩

#print axioms paths_iff_assignment

end RailBridge.Layers

namespace SymmetricLimits
open RailBridge.Layers

variable {g : ℕ → ℕ}

/-- At denominator two the assignment test covers the full half-integral bound. -/
theorem half_integral_iff_assignment (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    HalfIntegralBound ↔ AssignmentTest 2 g :=
  half_integral_iff_paths.trans (paths_iff_assignment (by decide) hg)

/-- For the general statement the tests can omit any finite set of denominators. -/
theorem four_thirds_iff_assignment (b : ℕ) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → AssignmentTest d g := by
  rw [four_thirds_iff_paths b]
  exact forall_congr' fun _ => forall_congr' fun _ => paths_iff_assignment (by omega) hg

#print axioms four_thirds_iff_assignment
#print axioms half_integral_iff_assignment

end SymmetricLimits
