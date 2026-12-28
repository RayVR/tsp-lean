import SquareSwitch.Tours

/-!
# The same saving on every cap edge

Protect the star of one vertex at a time. Each edge gets the saving
twice. The visits and path lengths stay fixed.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap Subdivision Subdivision.LineCore Chords
open TSPRealTours RailMixture FractionalCuts
open scoped Classical

namespace Switches
variable {I T V : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype T] [DecidableEq T]
    {R : Equiv.Perm (I × Bool)} (s : Switches (edge R) T)
    [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

omit [Nonempty I] in
private theorem twice (hR : ∀ p, p.1 ≠ (R p).1) (w : I × Bool → ℝ) :
    (∑ v, ∑ p ∈ star (edge R) v, w p) = 2 * ∑ p, w p := by
  simp only [Paired.star,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have h (v : I) :
      (if decide ((edge R p).1 = v) ≠ decide ((edge R p).2 = v) then w p else 0) =
        (if (edge R p).1 = v then w p else 0) + (if (edge R p).2 = v then w p else 0) := by
    have hn : (edge R p).1 ≠ (edge R p).2 := hR p
    by_cases h : (edge R p).1 = v
    · simp [h,(show (edge R p).2 ≠ v from hn.symm.trans_eq h)]
    simp [h]
  simp_rw [h]
  simp [sum_add_distrib,two_mul]

/-- The discount on cap cost per tour is one third divided by
the number of contracted paths. -/
theorem uniform (hR : ∀ p, p.1 ≠ (R p).1) (hg : Quartic (edge R)) (hw : s.WideRows)
    (r : V) (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    let n := Fintype.card (Finset T)
    ∃ l : I × Fin (3*(4*n)) → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) + 4*n * portSum r L R c ≤
          Fintype.card I * (16*n * objective c x) := by
  intro n
  choose l hl hb using fun v => s.tours hR hg hw (star (edge R) v)
    (hg.degree v).le r hcover hL hv
  refine ⟨fun j => l j.1 j.2,fun j => hl _ _,fun c hs hz hn ht => ?_⟩
  have h := sum_le_sum (s := univ) (fun v _ => hb v c hs hz hn ht)
  rw [sum_add_distrib,← mul_sum,twice hR,sum_const,card_univ,nsmul_eq_mul] at h
  rw [Fintype.sum_prod_type]
  unfold portSum
  unfold n
  linarith only [h]

#print axioms uniform

end Switches

end
end RailBridge.SquareSwitch
