import ColorPartitionBudget
import ComplementaryPrice
import RegularGraphPoint

/-!
# A fixed distribution of tours from complementary colors

The price test can select a different pair for each price.
The conclusion uses the same distribution for all symmetric metrics.
-/

namespace RailBridge

open Finset TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- One connector budget of one sixth suffices for all colors. -/
theorem even_partition_tours [Nontrivial V] {I D : Type} [Fintype I] [Fintype D] [Nonempty D]
    (r : V) (hall : Connected g univ) {p : I → ℝ} {T : I × D → Finset E}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hu : ∀ i e, ∃! d, e ∈ T (i, d))
    (he : ∀ a, EvenState g (T a))
    (hb : PartitionBounds (fun _ => g) T (fun a => p a.1) (fun _ => 1 / 6)) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        4 / 3 * objective c (graphPoint (2 * Fintype.card D) g) := by
  obtain ⟨A, _, q, l, hq, ht, hl, hcost⟩ := color_partition_mixture r hall hp hp1 hu he hb
  refine ⟨A, inferInstance, q, l, hq, ht, hl, ?_⟩
  intro c cs cz cn ct
  refine (hcost c cs cz cn ct).trans_eq ?_
  rw [graphPoint_cost _ _ _ cs, ← mul_sum]
  push_cast
  ring

theorem complementary_unique {I : Type} (T : I × Bool → Finset E)
    (hc : ∀ i, T (i, true) = (T (i, false))ᶜ) (i : I) (e : E) :
    ∃! d, e ∈ T (i,d) := by
  by_cases h : e ∈ T (i,false)
  · exact ⟨false, h, fun d hd => by cases d <;> simp_all⟩
  · exact ⟨true, by simp [hc,h], fun d hd => by cases d <;> simp_all⟩

/-- The mean load is at most one half plus the connector budget of each edge. -/
theorem complementary_tours [Nontrivial V] (r : V) {b : E → ℝ} (hall : Connected g univ)
    (he : EvenState g univ)
    (hprice : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ s h : Finset E, EvenState g s ∧ Connected g (s ∪ h) ∧ Connected g (sᶜ ∪ h) ∧
        (∑ e ∈ h, w e) ≤ ∑ e, b e * w e) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤ ∑ e, (1 / 2 + b e) * c (g e).1 (g e).2 := by
  obtain ⟨I, _, p, T, hp, hp1, hT, hc, hb⟩ :=
    (complementary_price_iff hall he).mp hprice
  obtain ⟨A, _, q, l, hq, ht, hl, hcost⟩ :=
    color_partition_mixture r hall hp hp1 (complementary_unique T hc) hT hb
  refine ⟨A, inferInstance, q, l, hq, ht, hl, ?_⟩
  intro c cs cz cn ct
  refine (hcost c cs cz cn ct).trans_eq (sum_congr rfl fun e _ => ?_)
  rw [Fintype.card_bool]
  push_cast
  ring

#print axioms even_partition_tours
#print axioms complementary_tours

end RailBridge
