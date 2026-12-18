import ComplementaryTour
import CheapRails
import TriangleCount
import TrianglePrice
import PairedCost

/-!
# The four-thirds bound from two partitions

The proof selects the same path on each triangle for the two factors.
Each other edge is available for a repair of the opposite factor.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- The double rails of a pair of complementary factors cost at most one third. -/
theorem cheap_factors (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ D : Finset I, 3 * (∑ i ∈ D, w i) ≤ ∑ i, w i ∧
      ∃ S : Finset (I × Bool), ∀ P ∈ ({S, Sᶜ} : Finset (Finset (I × Bool))),
        (∀ i, portDegree C P (i, false) + portDegree C P (i, true) = 2) ∧
        (∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1) := by
  obtain ⟨B, he, hb⟩ := cheap_rails C hC (thirds_point C hC h4) w
  obtain ⟨D, hsub, hs⟩ := factor_bits C B hb
  have hd : ∑ i ∈ D, w i ≤ ∑ i ∈ B, w i :=
    sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
  exact ⟨D, by linarith only [hd, he], hs⟩

/-- The two partitions can have different ratios of tree size to available edges. -/
theorem partition_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (A : Finset (I × Bool)) (hA : CoveredCaps C (trianglePorts C) A)
    (hpair : ∀ S : Finset (I × Bool),
      (∀ i, portDegree C S (i, false) + portDegree C S (i, true) = 2) →
      (∀ i, portDegree C Sᶜ (i, false) + portDegree C Sᶜ (i, true) = 2) →
      ∀ f g : I → I,
        (∀ j ∈ S ∪ A, f j.1 = f (C j).1) →
        (∀ j ∈ Sᶜ ∪ A, g j.1 = g (C j).1) →
        let ends := fun j => (j.1, (C j).1)
        4 * density ends f ≤ 1 ∧ 4 * density ends g ≤ 1 ∧
          1 ≤ (2 - 6 * density ends f) * (2 - 6 * density ends g))
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤
      4 / 3 * ((∑ i, line c (L i)) + portSum r L C c / 2) := by
  let w (j : I × Bool) := c (portCity r L j) (portCity r L (C j))
  let R := fun i => line c (L i)
  let T := trianglePorts C
  let tag := fun j => (C.symm j).1
  obtain ⟨price, hpos, hcharge⟩ := penalty_price T tag R w
    (fun _ => line_nonneg c hn _) (fun _ => hn _ _)
  obtain ⟨D, hd, S, hs⟩ := cheap_factors C hC h4 price hpos
  let U := T.filter fun j => tag j ∈ D
  have hu : U ⊆ T := filter_subset _ _
  obtain ⟨hlo, hpoint⟩ := triangle_count C D S (hs S (by simp)).2
  obtain ⟨hhi, hvalue⟩ := hcharge D hd hlo
  have hD := hpoint hhi
  obtain ⟨a, l, hl, h⟩ := complementary_tour r L hcover hL C h4 T (T \ U)
    sdiff_subset A hA D S (fun P hp => (hs P hp).2) (by
      intro P hp
      have hX : P \ T ∪ T \ U = triangleChoice C D P := (triangleChoice_eq C D P).symm
      rw [hX]
      exact ⟨triangle_degree C D P hD hp, triangle_links C D P hD⟩)
    (2 / 3) (by
      intro f g hf hg m x y hx hy hx' hy'
      obtain ⟨h₁, h₂, hh⟩ :=
        hpair S (hs S (by simp)).1 (hs Sᶜ (by simp)).1 f g hf hg
      exact paired_cost m x y _ _ hx hy h₁ h₂ hh hx' hy') c hc h0 hn ht
  refine ⟨a, l, hl, ?_⟩
  change _ ≤ (∑ i, R i) + (∑ i ∈ D, R i) +
    (∑ j ∈ T \ U, w j) + 2 / 3 * (∑ j ∈ A \ T, w j) +
      2 / 3 * ∑ j ∈ Aᶜ, w j at h
  change 3 * (∑ i ∈ D, R i) - 3 * (∑ j ∈ U, w j) ≤ _ at hvalue
  change _ ≤ 4 / 3 * ((∑ i, R i) + (∑ j, w j) / 2)
  rw [sum_sdiff_eq_sub hu, sum_sdiff_eq_sub (show T ⊆ A from hA.subset)] at h
  linarith only [h, hvalue, sum_add_sum_compl A w]

#print axioms partition_tour

end
end RailBridge
