import ColorTour
import InflatedPrice
import TriangleColorPrice
import RationalSplitCover

/-!
# Complementary colors on cubic graphs with triangles and doubled paths

Replace each cubic vertex with a triangle. Replace each edge with a path.
Each segment has two copies. The path lengths can differ.
The core can have two-edge cuts. The bound excludes repairs on a specified pair of adjacent triangles.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts TSPRealTours

variable {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {L : I → List V}
    (r : V) (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h2 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hL : ∀ i, 2 ≤ (L i).length) (hc : ∀ v, ∃ i, v ∈ L i)

include hR htri h2 hL hc

/-- The two colors have zero repair budget on the triangles at the ends of edge `i`. -/
theorem cubic_inflation_price (i : I)
    (w : (I × Bool) ⊕ (RailEdge L × Bool) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ s h, EvenState (inflated r L R) s ∧ Connected (inflated r L R) (s ∪ h) ∧
      Connected (inflated r L R) (sᶜ ∪ h) ∧
      (∑ e ∈ h, w e) ≤ ∑ e,
        Sum.elim (fun p => if p ∈ remoteDarts R i then (1 : ℝ) / 6 else 0)
          (fun _ => 1 / 6) e * w e := by
  obtain ⟨k, hk, D, hd, hfreq⟩ :=
    exists_matching_cover R hR (four_of_min_cut htri h2 le_rfl) htri
  exact inflated_price r hL hc (remoteDarts R i)
    (fun a ha u _ => triangle_color_price hR htri h2 hk hd hfreq i a ha u) w hw

variable [Fintype V] [DecidableEq V] [Nontrivial V]

/-- One distribution of tours meets the bound for all symmetric metrics. -/
theorem cubic_inflation_tours (i : I) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) +
        (∑ p ∈ (remoteDarts R i)ᶜ, c (portCity r L p) (portCity r L (R p))) / 6 ≤
          4 / 3 * objective c (graphPoint 4 (inflated r L R)) := by
  have hp := cubic_inflation_price r hR htri h2 hL hc i
  obtain ⟨_, _, _, ha, _, _⟩ := hp (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨A, _, q, l, hq, ht, hl, hcost⟩ :=
    complementary_tours r (connected_mono ha (subset_univ _)) (inflated_even_all r L R) hp
  refine ⟨A, inferInstance, q, l, hq, ht, hl, ?_⟩
  intro c cs cz cn ct
  refine (add_le_add (hcost c cs cz cn ct) le_rfl).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← univ_inter (remoteDarts R i)ᶜ, ← filter_mem_eq_inter, sum_filter, sum_div]
  push_cast
  rw [add_right_comm, ← sum_add_distrib]
  rw [← mul_assoc, mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    by_cases he : p ∈ remoteDarts R i <;>
      simp only [inflated, Sum.elim_inl, mem_compl, he, not_true, not_false_eq_true,
        if_false, if_true] <;> ring
  · refine sum_congr rfl fun e _ => ?_
    simp only [Sum.elim_inr]
    ring

#print axioms cubic_inflation_price
#print axioms cubic_inflation_tours

end CutParityLaw.Triangles
