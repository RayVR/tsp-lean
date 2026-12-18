import ClusterCaps
import ClusterChanges

/-!
# Two rows of labels with triangle caps

Each triangle uses two consecutive labels in the first row and one label in the second.
Two steps along a cycle in the second row must give the same component of the first row.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts TourHull

variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]

theorem cluster_mixture (R P : Equiv.Perm X) (hR : ∀ i, R i ≠ i) (h2 : ∀ i, P (P i) ≠ i)
    (hsame : ∀ f : X → Bool, (∀ i, f i = f (R i)) → ∀ i, f i = f (P (P i)))
    (hconn : ∀ f : X → Bool, (∀ i, f i = f (R i)) →
      (∀ i, f i = f (P i)) → ∀ i j, f i = f j)
    (r : V) (L : (X × Bool) → List V) (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ i, line c (L i)) + portSum r L (clusterCaps R P) c / 2) ∧
      ∃ T : V → V → V → ℝ,
        (∀ i a b, 0 ≤ T i a b) ∧ (∀ i a b, T i a b = T i b a) ∧
        (∀ i a, T i a a = 0) ∧ (∀ i a, T i i a = 0) ∧
        (∀ i, ∑ a, used T i a = 2 / 3) ∧
        residual (fun i j => 4 / 3 * x i j) T ∈ convexHull ℝ (points r) := by
  let C := clusterCaps R P
  have h4 (g : X × Bool → Bool) (hg : PathSubtour.Nonconstant g) :
      4 ≤ (univ.filter fun j : (X × Bool) × Bool => g j.1 ≠ g (C j).1).card := by
    rw [show C = clusterCaps R P from rfl, clusterCaps_count]
    refine cluster_changes R P h2 hsame hconn _ _ ?_
    by_contra! hh
    obtain ⟨⟨i,b⟩, ⟨j,d⟩, h⟩ := hg
    apply h
    cases b <;> cases d <;> simpa only [← hh.2] using hh.1 i j
  have halt (g : X × Bool → Bool)
      (hg : ∀ j ∈ trianglePorts C, g j.1 = g (C j).1) :
      ∀ j : (X × Bool) × Bool, g j.1 = g (C (C j)).1 := by
    have hr (x : X) : g (x, false) = g (R x, false) :=
      hg ((x, false), false) (by simp [C, trianglePorts])
    have hb (x : X) : g (x, true) = g (x, false) :=
      hg ((x, true), false) (by simp [C, trianglePorts])
    have hp := hsame (fun i => g (i, false)) hr
    rintro ⟨⟨x, s⟩, t⟩
    cases s <;> cases t
    · simp [C, hb]
    · simpa [C, hb] using (hr (R.symm x)).symm
    · simpa [C, hb] using hr x
    · simpa [C, hb] using hp x
  obtain ⟨A, hA, hc⟩ := alternating_cover C h4 (clusterCaps_two R P h2) halt
  refine cyclic_mixture r L hall hd hcover hL hcard C (clusterCaps_ne R P hR h2) h4
    A hA (fun _ => 0) (by simp) ?_
  rintro g ⟨i, j, hij⟩ hg _
  exact (hij (hc g hg i j)).elim

#print axioms cluster_mixture

end RailBridge
