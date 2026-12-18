import PartitionTour
import PartitionPair
import FactorCharge
import PermutationPoint
import TwoCapBound

/-!
# Tour bounds from cuts of the contracted graph

A cut that respects one factor can use only edges from its complement.
The cut bound includes the charges on the labels of one shore.
With two components, a cut of size four suffices.
-/

namespace RailBridge

open Finset TSPRealTours RailMixture FractionalCuts TourHull

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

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
  have hprice (P : Finset (I × Bool))
      (hp : ∀ i, portDegree C Pᶜ (i, false) + portDegree C Pᶜ (i, true) = 2)
      (f : I → I) (hf : ∀ j ∈ P ∪ (∅ : Finset (I × Bool)), f j.1 = f (C j).1) :
      density (fun j => (j.1, (C j).1)) f ≤ 2 / (k : ℝ) := by
    rw [le_div_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk), mul_comm]
    exact factor_charge C ∅ k (fun _ => 0) (by simp) (by
      intro g hg _ hb
      simpa using hcut g hg hb) P hp f hf
  obtain ⟨a, l, hl, h⟩ :=
    complementary_tour r L hcover hL C h4 ∅ ∅ (by simp) ∅ .start
      D S (fun P hp => (hs P hp).2) (by
        intro P hp
        simpa using hp)
      (1 / 2 + 2 / (k : ℝ)) (by
        intro f g hf hg m x y hx hy h₁ h₂
        have hu := hprice S (hs Sᶜ (by simp)).1 f hf
        have hv := hprice Sᶜ (by simpa using (hs S (by simp)).1) g hg
        linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hu hy,
          mul_le_mul_of_nonneg_right hv hx]) c hc h0 hn ht
  simp at h
  unfold portSum
  exact ⟨a, l, hl, by linarith only [h, hd]⟩

/-- The bound on cuts that respect the covered cycles includes a total charge of twelve. -/
theorem triangle_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (A : Finset (I × Bool)) (hA : CoveredCaps C (trianglePorts C) A)
    (tax : I → ℕ) (hbudget : ∑ i, tax i ≤ 12)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      (∀ j ∈ A, g j.1 = g (C j).1) →
      (∀ b, (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
        2 * (univ.filter fun i => g i = b).card) →
      12 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card +
        ∑ i ∈ univ.filter (fun i => g i = true), tax i)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤
      4 / 3 * ((∑ i, line c (L i)) + portSum r L C c / 2) := by
  refine partition_tour r L hcover hL C hC h4 A hA ?_ c hc h0 hn ht
  intro S hs ht' f g hf hg
  have h := factor_charge C A 12 tax hbudget hcut
  have h₁ := h S ht' f hf
  have h₂ := h Sᶜ (by simpa using hs) g hg
  norm_num at h₁ h₂
  refine ⟨by linarith only [h₁], by linarith only [h₂], ?_⟩
  exact one_le_mul_of_one_le_of_one_le (by linarith only [h₁]) (by linarith only [h₂])

/-- If the covered cycles leave at most two components, a cut of size four suffices. -/
theorem two_component_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (A : Finset (I × Bool)) (hA : CoveredCaps C (trianglePorts C) A)
    (htwo : ∀ f : I → I, (∀ j ∈ A, f j.1 = f (C j).1) →
      (univ.image f).card ≤ 2)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤
      4 / 3 * ((∑ i, line c (L i)) + portSum r L C c / 2) := by
  refine partition_tour r L hcover hL C hC h4 A hA ?_ c hc h0 hn ht
  intro S _ _ f g hf hg
  obtain ⟨h₁, h₂, hz⟩ := two_blocks (fun j : I × Bool => (j.1, (C j).1)) A
    h4 htwo f g (fun j hj => hf j (mem_union_right _ hj))
    (fun j hj => hg j (mem_union_right _ hj)) (by
      intro j
      by_cases hj : j ∈ S
      · exact Or.inl (hf j (mem_union_left _ hj))
      · exact Or.inr (hg j (mem_union_left _ (mem_compl.mpr hj))))
  exact ⟨h₁, h₂, paired_quarter _ _ h₁ h₂ hz⟩

/-- The result includes one square or pentagon with an arbitrary number of triangles. -/
theorem short_exception_tour [Nonempty I] [Nontrivial V]
    (r : V) (L : I → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (hshort : (trianglePorts C)ᶜ.card ≤ 5)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (h0 : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ a l, IsTour a l ∧ pathCost c a l a ≤
      4 / 3 * ((∑ i, line c (L i)) + portSum r L C c / 2) := by
  refine two_component_tour r L hcover hL C hC h4 (trianglePorts C) .start ?_ c hc h0 hn ht
  intro f hf
  have h := blocks_left (fun j : I × Bool => (j.1, (C j).1)) (trianglePorts C) h4 f hf
  omega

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
  exact short_exception_tour r L hcover hL C hC h4 (by simp [trianglePorts, htri])
    c hc h0 hn ht

/-- The cut condition after the local replacements gives one tour mixture at four thirds. -/
theorem cyclic_mixture
    (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hcard : 3 ≤ Fintype.card V)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (A : Finset (I × Bool)) (hA : CoveredCaps C (trianglePorts C) A)
    (tax : I → ℕ) (hbudget : ∑ i, tax i ≤ 12)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      (∀ j ∈ A, g j.1 = g (C j).1) →
      (∀ b, (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card ≤
        2 * (univ.filter fun i => g i = b).card) →
      12 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card +
        ∑ i ∈ univ.filter (fun i => g i = true), tax i) :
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
    triangle_tour r L hcover hL C hC h4 A hA tax hbudget hcut c hc h0 hn ht
  obtain ⟨z, hz, heq⟩ := mem_of_tour hcard hl
  refine ⟨z, points_reanchor hz, ?_⟩
  rw [heq c hc, hval c hc]
  exact hle

#print axioms cyclic_tour
#print axioms triangle_tour
#print axioms two_component_tour
#print axioms short_exception_tour
#print axioms all_triangles_tour
#print axioms cyclic_mixture

end
end RailBridge
