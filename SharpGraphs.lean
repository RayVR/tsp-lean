import MetricGraphs
import PetersenCycles
import PetersenObstruction
import PetersenFeasible

/-!
# An exact bound on the Petersen metric

The graph has no Hamiltonian cycle. A Hamiltonian cycle exists
after the removal of a vertex or the addition of a missing edge.
All ten vertices can have different groups.
-/

namespace GraphTours
open FractionalCuts TSPRealTours SelectedCutTours

/-- An edge-maximal hypohamiltonian graph. -/
structure MaximalHypohamiltonian {J : Type} (g : J → J → Bool) : Prop where
  symm : ∀ a b, g a b = g b a
  loopless : ∀ a, g a a = false
  obstruction : ∀ r l, IsTour r l → ∃ e ∈ arcs r l r, g e.1 e.2 = false
  deletion : ∀ i, ∃ (r : J) (l : List J), (r::l).Nodup ∧ i ∉ r::l ∧
    (∀ v : J, v ≠ i → v ∈ r::l) ∧ (∀ e ∈ arcs r l r, g e.1 e.2 = true)
  maximal : ∀ u v, u ≠ v → g u v = false →
    ∃ l, IsTour u l ∧ ∀ e ∈ arcs u l u, g e.1 e.2 = true ∨ e = (v,u)

theorem Strengthened.hypohamiltonian {J V : Type} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {g : J → J → Bool} {f : V → J}
    {m : ℕ} {y : V → V → ℝ} (h : Strengthened m y)
    (hg : MaximalHypohamiltonian g) (ht : ∀ v a b, g v a = true → g v b = true → g a b = false)
    (hm : m ≤ Fintype.card J) (hf : Function.Surjective f) :
    (Fintype.card J : ℝ) + 1 ≤ objective (fun a b => edgePrice g (f a) (f b)) y :=
  h.2 hm g id f hg.symm hg.obstruction hf Function.surjective_id (of_triangle_free ht)

end GraphTours

namespace Petersen
open Finset GraphTours FractionalCuts TSPRealTours

theorem hypohamiltonian : MaximalHypohamiltonian adj :=
  ⟨symm,loopless,obstruction,deletion,maximal⟩

theorem point_value : objective (edgePrice adj) point = 10 := by
  have he (u v : City) : edgePrice adj u v * point u v = point u v := by
    by_cases huv : u = v
    · simp [huv,point,loopless]
    · unfold edgePrice point
      split_ifs <;> norm_num
  simp [objective,he,feasible.row_sum,City]
  norm_num

theorem lower {y : City → City → ℝ} (hy : Strengthened 10 y) :
    11 ≤ objective (edgePrice adj) y := by
  have h := hy.hypohamiltonian hypohamiltonian triangle_free (by simp [City]) Function.surjective_id
  norm_num [City] at h
  exact h

/-- The subtour relaxation has value ten. The graph inequalities and
the tours have the same minimum of eleven. -/
theorem metric_graphs_sharp :
    let c := edgePrice adj
    IsLPOptimum c point ∧ objective c point = 10 ∧
    IsLeast {q : ℝ | ∃ y, Strengthened 10 y ∧ objective c y = q} 11 ∧
    IsLeast {q : ℝ | ∃ r l, IsTour r l ∧ pathCost c r l r = q} 11 := by
  have hs := (edgePrice_metric adj symm).2.2
  refine ⟨⟨feasible,?_⟩,point_value,⟨?_,?_⟩,?_,?_⟩
  · intro y hy
    rw [point_value]
    simpa [City] using price_lower adj Function.surjective_id hy
  · obtain ⟨y,hy,hcost⟩ := metric_graphs (m := 10) (by decide) hs.1 hs.2 feasible
    rw [point_value] at hcost
    refine ⟨y,hy,le_antisymm ?_ (lower hy)⟩
    norm_num at hcost
    linarith
  · rintro _ ⟨y,hy,rfl⟩
    exact lower hy
  · refine ⟨0,[1,2,3,4,9,6,8,5,7],?_,?_⟩
    · unfold IsTour
      decide
    · simp (config := {decide := true}) only [pathCost,edgePrice,ite_true,ite_false]
      norm_num
  · rintro _ ⟨r,l,ht,rfl⟩
    have h := GraphTours.valid symm obstruction Function.surjective_id ht
    norm_num [City] at h
    exact h

#print axioms hypohamiltonian
#print axioms metric_graphs_sharp
end Petersen
