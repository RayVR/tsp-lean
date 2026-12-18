import ComplementaryTour
import PortPermutations

/-!
# A subtour point from a permutation of ports

Orient each cycle on the ends of the paths. A matching between
outgoing and incoming ports splits the edges into two permutations
on the labels. They can each have more than one cycle.
-/

namespace RailBridge

open Finset FractionalCuts TSPRealTours RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V]

omit [DecidableEq I] [Nonempty I] in
theorem sum_two_ports {M : Type} [AddCommMonoid M] (p : I → Bool) (f : I × Bool → M) :
    (∑ j, f j) = (∑ i, f (i, p i)) + ∑ i, f (i, !p i) := by
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases p i <;> simp [add_comm]

/-- Four cap edges on each nontrivial label cut give subtour feasibility. -/
theorem exists_factor_point (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ i, line c (L i)) + portSum r L C c / 2 := by
  obtain ⟨A, B, p, q, ha, hb⟩ := port_permutations C
  have hA (i : I) : A i ≠ i := by simpa [ha] using (hC (i, p i)).symm
  have hB (i : I) : B i ≠ i := by simpa [hb] using (hC (i, !p i)).symm
  have hbal (i : I) (g : Bool → ℝ) : g (p i) + g (q i) + g (!p i) + g (!q i) =
      2 * (g false + g true) := by
    cases p i <;> cases q i <;> simp <;> ring
  have hfour (g : I → Bool) (hg : PathSubtour.Nonconstant g) :
      4 ≤ (∑ i, if g i ≠ g (A i) then (1 : ℝ) else 0) +
        ∑ i, if g i ≠ g (B i) then (1 : ℝ) else 0 := by
    have hn : (4 : ℝ) ≤ ∑ j : I × Bool, if g j.1 ≠ g (C j).1 then 1 else 0 := by
      rw [sum_boole]
      exact_mod_cast h4 g hg
    rw [sum_two_ports p] at hn
    simpa only [ha, hb] using hn
  obtain ⟨x, hx, hval⟩ := exists_port_point r L hall hdisj hcover hL A B p q
    (fun i => !p i) (fun i => !q i) hbal hA hB hfour
  refine ⟨x, hx, fun c hc => ?_⟩
  rw [hval c hc]
  unfold portSum
  rw [sum_two_ports p]
  simp only [ha, hb, portCity, portValue, tip]

#print axioms exists_factor_point

end
end RailBridge
