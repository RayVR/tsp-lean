import MatchingJoin
import StrictMatching

/-!
# Perfect matching decomposition

The proof uses the odd cut description of the perfect matching polytope.
At a nontrivial tight odd cut, contract each side and couple the
resulting matchings at their exposed vertices. If no such cut exists,
the support of an extreme point specifies a perfect matching.

The factor of two gives the degree convention of the tour relaxation.
-/

namespace OddMatching
open FractionalCuts Finset

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Each point that satisfies the odd cut conditions is a finite mixture of perfect matchings. -/
theorem Point.mixture (hx : Point x) : Mixture x := by
  generalize h : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    refine mixture_of_extreme ?_ hx
    intro y he
    have hy : Point y := he.1
    by_cases hc : ∀ S : Finset V, Odd S.card → cutWeight y S = 2 →
        S.card = 1 ∨ Sᶜ.card = 1
    · exact (strict_atom he hc).mixture
    push_neg at hc
    obtain ⟨S,ho,ht,h1,h2⟩ := hc
    have hn := hy.even
    have hs := card_add_card_compl S
    have hc : Odd Sᶜ.card := by
      rw [Nat.odd_iff] at ho ⊢
      rw [Nat.even_iff] at hn
      omega
    have hS := ho.pos
    have hT := hc.pos
    apply join_shrinks hy S
    · exact ih (Fintype.card (Option ↥S)) (by
        rw [Fintype.card_option,Fintype.card_coe]; omega) (hy.shrink S ho ht) rfl
    · exact ih (Fintype.card (Option ↥Sᶜ)) (by
        rw [Fintype.card_option,Fintype.card_coe]; omega)
        (hy.shrink Sᶜ hc ((cutWeight_compl hy.symm S).trans ht)) rfl

theorem matching_polytope : {x : V → V → ℝ | Point x} =
    convexHull ℝ {x | Atom x} := by
  apply Set.Subset.antisymm
  · intro x hx
    exact mixture_iff.mp (Point.mixture hx)
  exact convexHull_min (fun x hx => Atom.point hx) convex_point

#print axioms Point.mixture
#print axioms matching_polytope
end OddMatching
