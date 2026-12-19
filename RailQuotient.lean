import PermutationPoint
import TightQuotient

/-!
# The quotient on rail labels

A cost that is constant between two rails and zero inside each rail
depends only on the cap edges between their labels.
-/

namespace RailBridge

open Finset FractionalCuts RailMixture

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
    {x : V → V → ℝ} {L : I → List V} {r : V} {C : Equiv.Perm (I × Bool)}

theorem rail_objective_quotient
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j)) (hL : ∀ i, 2 ≤ (L i).length)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L C c / 2)
    (c : I → I → ℝ) (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0) :
    2 * objective (fun u v => c (component L u) (component L v)) x =
      ∑ p, c p.1 (C p).1 := by
  have hline (i : I) :
      line (fun u v => c (component L u) (component L v)) (L i) = 0 :=
    line_of_constant c hz _ i _ (fun _ hu => component_eq hd hu)
  have hp (p : I × Bool) : component L (portCity r L p) = p.1 :=
    component_eq hd (portCity_mem r L hL p)
  rw [hv _ (fun u v => hs _ _)]
  simp only [hline, sum_const_zero, zero_add, portSum, hp]
  ring

omit [Fintype V] in
theorem component_surjective (r : V) (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) :
    Function.Surjective (component L) := by
  intro i
  exact ⟨portCity r L (i, false), component_eq hd (portCity_mem r L hL (i, false))⟩

theorem not_cycleCuts_of_simple_caps [DecidableEq I]
    (hx : SubtourFeasible x)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j)) (hL : ∀ i, 2 ≤ (L i).length)
    (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L C c / 2)
    (hi : 3 ≤ Fintype.card I)
    (hne : ∀ p, p.1 ≠ (C p).1)
    (hs : Function.Injective fun p => s(p.1, (C p).1)) :
    ¬ HasStrictCycleCuts x := by
  refine not_cycleCuts_of_simple_quotient hx _ (component_surjective r hd hL) hi
    Prod.fst (fun p => (C p).1) hne hs ?_ (rail_objective_quotient hd hL hv)
  intro g
  rw [sum_add_distrib, Equiv.sum_comp C (fun p => g p.1), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sum_add_distrib]
  ring

end RailBridge
