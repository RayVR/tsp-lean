import PlaneSteps
import DigitSteps

/-!
# Exact distances in the graph of Euclidean unit pairs

A unit shift between residues becomes two steps in the plane.
The graph distance counts edges. It places no charge on the
Euclidean length of a chord between nonadjacent vertices.
-/

namespace RailBridge.UnitPlane
open Finset
noncomputable section

open RailBridge.Digits

private theorem height_walk {X : Type} {G : SimpleGraph X}
    (F : X → ℤ) (hf : ∀ p q, G.Adj p q → F p ≤ F q + 1)
    {x y : X} (w : G.Walk x y) : F x ≤ F y + w.length := by
  induction w with
  | nil => simp
  | cons e _ ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := hf _ _ e
    omega

/-- A uniform upper bound on the difference of all integer heights
implies reachability and the same bound on the shortest path. -/
private theorem bounded_heights {X : Type} {G : SimpleGraph X} {x y : X} {n : ℕ}
    (h : ∀ F : X → ℤ, (∀ p q, G.Adj p q → F p ≤ F q + 1) → F x ≤ F y + n) :
    G.Reachable x y ∧ G.dist x y ≤ n := by
  classical
  have hr : G.Reachable x y := by
    by_contra hn
    let F (p) := if G.Reachable p y then (0 : ℤ) else n + 1
    have he (p q) (hpq : G.Adj p q) : F p ≤ F q + 1 := by
      have hi : G.Reachable p y ↔ G.Reachable q y :=
        ⟨hpq.symm.reachable.trans, hpq.reachable.trans⟩
      simp [F,hi]
    have hxy := h F he
    have hy : G.Reachable y y := .rfl
    simp [F,hn,hy] at hxy
  refine ⟨hr,?_⟩
  have hd (p q) (hpq : G.Adj p q) : (G.dist p y : ℤ) ≤ G.dist q y + 1 := by
    by_cases hq : G.Reachable q y
    · obtain ⟨w,hw⟩ := hq.exists_walk_length_eq_dist
      have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hpq w)
      rw [SimpleGraph.Walk.length_cons,hw] at hle
      omega
    have hp : ¬G.Reachable p y := fun hi => hq (hpq.symm.reachable.trans hi)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hp]
    omega
  have hxy := h (fun p => (G.dist p y : ℤ)) hd
  simpa [SimpleGraph.dist_self] using hxy

variable {L D : ℕ}

theorem reverse_shift {z : ZMod ((2*L+1)^D)} (hz : z ∈ shifts L D) : -z ∈ shifts L D := by
  rw [mem_shifts] at hz ⊢
  have he := distance_symm L D 0 z
  simp only [distance,sub_zero,zero_sub] at he
  exact he ▸ hz

/-- The two integer halves of a plane height each have unit slope
on the shifts. Their sum gives the original height at the base. -/
theorem base_halves {F : ℝ × ℝ → ℤ}
    (h : ∀ p q, (graph (shifts L D)).Adj p q → F p ≤ F q + 1)
    (a : ℤ) (x : ZMod ((2*L+1)^D)) (z) (hz : z ∈ shifts L D) :
    (F (base x) + a) / 2 ≤ (F (base (x+z)) + a) / 2 + 1 := by
  have := base_slope h x z hz
  omega

/-- All unit pairs of the plane set enter the graph. Its shortest
paths between base points have twice the digit distance. -/
theorem base_distance (L D : ℕ) (x y : ZMod ((2*L+1)^D)) :
    (graph (shifts L D)).Reachable (base x) (base y) ∧
    (graph (shifts L D)).dist (base x) (base y) = 2 * distance L D x y := by
  obtain ⟨hr,hd⟩ : (graph (shifts L D)).Reachable (base x) (base y) ∧
      (graph (shifts L D)).dist (base x) (base y) ≤ 2 * distance L D x y := by
    apply bounded_heights
    intro F hf
    have hh (a : ℤ) := shift_lipschitz (fun p => (F (base p) + a) / 2)
      (base_halves hf a) x y
    have h₀ := hh 0
    have h₁ := hh 1
    omega
  refine ⟨hr,le_antisymm hd ?_⟩
  let f (p) := (distance L D p y : ℤ)
  have hu (p) (z) (hz : z ∈ shifts L D) : f p ≤ f (p+z) + 1 := by
    have ht := distance_triangle L D p (p+z) y
    have := step_le p hz
    unfold f
    omega
  have hv (p) (z) (hz : z ∈ shifts L D) : f (p+z) ≤ f p + 1 := by
    simpa using hu (p+z) (-z) (reverse_shift hz)
  obtain ⟨F,he,hF⟩ := extend f hu hv
  obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
  have h := height_walk F hF w
  rw [he,he,hw] at h
  simp only [f,distance_self] at h
  omega

#print axioms base_distance

end
end RailBridge.UnitPlane
