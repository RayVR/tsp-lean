import CheapRails
import PermutationPoint
import TwoCapBound
import TriangleCount
import TrianglePrice

/-!
# Tour bounds from cuts of the contracted graph

A perfect matching pays for the double rails. A minimal subset
of those rails gives two complementary factors on the labels.
Cuts that respect one of these factors control the cost of the connections.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts TourHull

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

/-- A lower bound on cut sizes controls the cost of the repairs. -/
theorem cyclic_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (k : ℕ) (hk : 0 < k)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      (∀ b, (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
        2 * (univ.filter fun i => g i = b).card) →
      k ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧
      pathCost c a l a ≤ 4 / 3 * (∑ i, line c (L i)) +
        (1 / 2 + 2 / (k : ℝ)) * portSum r L C c := by
  obtain ⟨D, hd, S, hs⟩ :=
    cheap_factors C hC h4 (fun i => line c (L i)) (fun _ => line_nonneg c hn _)
  obtain ⟨a, l, hl, h⟩ :=
    complementary_tour r L hcover hL C h4 ∅ ∅ (by simp) k hk
      (fun g hg _ => hcut g hg) D S (by
        intro P hp
        simpa using hs P hp) c hc h0 hn ht
  simp only [sum_empty, add_zero, compl_empty] at h
  unfold portSum
  exact ⟨a, l, hl, by linarith only [h, hd]⟩

/-- A triangle has zero connection fee. The size condition applies only
to cuts with all three labels of each triangle on the same shore. -/
theorem triangle_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      (∀ j ∈ trianglePorts C, g j.1 = g (C j).1) →
      (∀ b, (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
        2 * (univ.filter fun i => g i = b).card) →
      12 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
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
    sdiff_subset 12 (by decide) hcut D S (by
      intro P hp
      refine ⟨(hs P hp).1, ?_⟩
      have hX : P \ T ∪ T \ U = triangleChoice C D P := (triangleChoice_eq C D P).symm
      rw [hX]
      exact ⟨triangle_degree C D P hD (hs P hp).2, triangle_links C D P hD⟩) c hc h0 hn ht
  refine ⟨a, l, hl, ?_⟩
  change _ ≤ (∑ i, R i) + (∑ i ∈ D, R i) +
    (∑ j ∈ T \ U, w j) + (1 / 2 + 2 / ((12 : ℕ) : ℝ)) * ∑ j ∈ Tᶜ, w j at h
  change 3 * (∑ i ∈ D, R i) - 3 * (∑ j ∈ U, w j) ≤ _ at hvalue
  change _ ≤ 4 / 3 * ((∑ i, R i) + (∑ j, w j) / 2)
  rw [sum_sdiff_eq_sub hu] at h
  norm_num at h
  linarith only [h, hvalue, sum_add_sum_compl T w]

/-- When all caps are triangles, only the usual subtour cut condition remains. -/
theorem all_triangles_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (htri : ∀ j, C (C (C j)) = j)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤
      4 / 3 * ((∑ i, line c (L i)) + portSum r L C c / 2) := by
  refine triangle_tour r L hcover hL C hC h4 ?_ c hc h0 hn ht
  intro g hg he _
  have h := h4 g hg
  have hs (j) : g j.1 = g (C j).1 := he j (by simp [trianglePorts, htri])
  rw [filter_eq_empty_iff.mpr (fun j _ hj => hj (hs j)), card_empty] at h
  omega

/-- The cut condition after the triangle replacements gives one tour mixture at four thirds. -/
theorem cyclic_mixture
    (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hcard : 3 ≤ Fintype.card V)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      (∀ j ∈ trianglePorts C, g j.1 = g (C j).1) →
      (∀ b, (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
        2 * (univ.filter fun i => g i = b).card) →
      12 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ i, line c (L i)) + portSum r L C c / 2) ∧
      ∃ T : V → V → V → ℝ,
        (∀ i a b, 0 ≤ T i a b) ∧ (∀ i a b, T i a b = T i b a) ∧
        (∀ i a, T i a a = 0) ∧ (∀ i a, T i i a = 0) ∧
        (∀ i, ∑ a, used T i a = 2 / 3) ∧
        residual (fun i j => 4 / 3 * x i j) T ∈ convexHull ℝ (points r) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nonempty I := ⟨(hcover r).choose⟩
  obtain ⟨x, hx, hval⟩ := exists_factor_point r L hall hdisj hcover hL C hC h4
  refine ⟨x, hx, hval, ?_⟩
  have hcost := (metric_detours_iff hcard r hx (4 / 3)).mp
  rw [show 2 * ((4 / 3 : ℝ) - 1) = 2 / 3 by norm_num] at hcost
  apply hcost
  intro c h0 hc hn ht
  obtain ⟨a, l, hl, hle⟩ :=
    triangle_tour r L hcover hL C hC h4 hcut c hc h0 hn ht
  obtain ⟨z, hz, heq⟩ := mem_of_tour hcard hl
  refine ⟨z, points_reanchor hz, ?_⟩
  rw [heq c hc, hval c hc]
  exact hle

#print axioms cheap_factors
#print axioms cyclic_tour
#print axioms triangle_tour
#print axioms all_triangles_tour
#print axioms cyclic_mixture

end
end RailBridge
