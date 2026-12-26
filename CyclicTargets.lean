import AssignmentTargets
import CyclicAssignment

/-!
# Four thirds from fractional assignments with common labels

One label at each city fixes the price table. An assignment pays
the capped distance on an advance by one and the full fee otherwise.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum

/-- The number of labels is independent of the number of cities
above the size threshold. The labeling can depend on the instance. -/
def CyclicTest (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∃ r s n : ℕ, t ≤ r ∧ t ≤ s ∧
  ∀ (W A : Type) [Fintype W] [DecidableEq W] [Fintype A]
    (u : W → A → ℕ) (y : W → W → ℝ), NetBox d g r s n u y →
    CyclicAssignment (fun i j => (boxDist u i j : ℝ)) s ((r : ℝ)*s)
      (4/3 * objective (fun i j => (boxDist u i j : ℝ)) y + Fintype.card W * (r : ℝ))

variable {d : ℕ} {g : ℕ → ℕ}

theorem PathTest.cyclic (H : PathTest (4/3) d) (hd : 0 < d) (g : ℕ → ℕ) :
    CyclicTest d g := by
  intro t ht
  refine ⟨t,t,0,le_rfl,le_rfl,?_⟩
  intro W A _ _ _ u y h
  obtain ⟨a,l,hl,hc⟩ := H.box_tour hd h.size u h.feasible h.uniform h.bipartite
  have hs := h.labels_le (by omega)
  apply (LocalAssignment.of_tour (R := (t : ℝ)*t)
    (le_refl (Fintype.card W)) hl hc).cyclic (fun _ _ => Nat.cast_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

theorem CyclicTest.assignment (H : CyclicTest d g) : AssignmentTest d g := by
  intro t ht
  obtain ⟨r,s,n,hr,hs,hh⟩ := H t ht
  exact ⟨r,s,n,hr,hs,fun W A _ _ _ u y h => (hh W A u y h).local_assignment⟩

theorem paths_iff_cyclic (hd : 0 < d) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    PathTest (4/3) d ↔ CyclicTest d g :=
  ⟨fun h => h.cyclic hd _,fun h => (paths_iff_assignment hd hg).mpr h.assignment⟩

#print axioms paths_iff_cyclic

end RailBridge.Layers

namespace SymmetricLimits
open RailBridge.Layers

variable {g : ℕ → ℕ}

/-- A fractional assignment at denominator two suffices with a common labeling. -/
theorem half_integral_iff_cyclic (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    HalfIntegralBound ↔ CyclicTest 2 g :=
  half_integral_iff_paths.trans (paths_iff_cyclic (by decide) hg)

theorem four_thirds_iff_cyclic (b : ℕ) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → CyclicTest d g := by
  rw [four_thirds_iff_paths b]
  exact forall_congr' fun _ => forall_congr' fun _ => paths_iff_cyclic (by omega) hg

#print axioms four_thirds_iff_cyclic
#print axioms half_integral_iff_cyclic

end SymmetricLimits
