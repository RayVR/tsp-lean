import CheapRails
import PermutationPoint
import TwoCapBound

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
    complementary_tour r L hcover hL C h4 k hk hcut D S hs c hc h0 hn ht
  exact ⟨a, l, hl, by linarith only [h, hd]⟩

/-- The cut condition at twelve gives one tour mixture at four thirds. -/
theorem cyclic_mixture
    (r : V) (L : I → List V) (hall : ∀ i, (L i).Nodup)
    (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hcard : 3 ≤ Fintype.card V)
    (C : Equiv.Perm (I × Bool)) (hC : ∀ j, j.1 ≠ (C j).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : I × Bool => g j.1 ≠ g (C j).1).card)
    (hcut : ∀ g : I → Bool, PathSubtour.Nonconstant g →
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
    cyclic_tour r L hcover hL C hC h4 12 (by decide) hcut c hc h0 hn ht
  obtain ⟨z, hz, heq⟩ := mem_of_tour hcard hl
  refine ⟨z, points_reanchor hz, ?_⟩
  rw [heq c hc, hval c hc]
  norm_num at hle
  linarith only [hle]

#print axioms cheap_factors
#print axioms cyclic_tour
#print axioms cyclic_mixture

end
end RailBridge
