import AvoidedConnectors
import DenseSide
import QuarticFactors
import RepairTours

/-!
# A single complementary pair for wide cycle cuts

A cut that misses a 2-factor contains a cycle on each side.
A width of twelve gives the connector budget for each such pair.
Six copies of each factor give twelve tours with equal weights.
-/

namespace RailBridge

open Finset TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] {g : E → V × V}

/-- The number of internal edges on this side equals or exceeds its vertex count. -/
theorem dense_of_factor {S : Finset E}
    (h2 : ∀ q : V → ℕ, (∑ e ∈ S, (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v)
    {f : V → Bool} (hf : PathSubtour.Nonconstant f)
    (hs : ∀ e ∈ S, f (g e).1 = f (g e).2) (b : Bool) :
    DenseSide g f b := by
  let X := univ.filter fun v => f v = b
  have hX : X.Nonempty := by
    obtain ⟨u,v,h⟩ := hf
    by_cases h' : f u = b
    · exact ⟨u, by simp [X,h']⟩
    · have hv : f v = b := by cases h₁ : f u <;> cases h₂ : f v <;> cases b <;> simp_all
      exact ⟨v, by simp [X,hv]⟩
  refine ⟨X,hX,fun _ h => (mem_filter.mp h).2, ?_⟩
  let A := S.filter fun e => (g e).1 ∈ X ∧ (g e).2 ∈ X
  have hA : 2 * A.card = 2 * X.card := by
    rw [← show (∑ v, if v ∈ X then 1 else 0 : ℕ) = X.card by simp, ← h2]
    unfold A
    rw [card_filter, mul_sum]
    refine sum_congr rfl fun e he => ?_
    by_cases h : f (g e).2 = b <;> simp [X, hs e he, h]
  have hsA : A ⊆ univ.filter (fun e => (g e).1 ∈ X ∧ (g e).2 ∈ X) :=
    filter_subset_filter _ (subset_univ _)
  exact le_trans (by omega : X.card ≤ A.card) (card_le_card hsA)

variable [DecidableEq E] [Nontrivial V]

/-- Six copies of each color use each edge for a double repair one time or less. -/
theorem twelve_tours (r : V) {T : Bool → Finset E} (hall : Connected g univ)
    (hu : ∀ e, ∃! d, e ∈ T d) (he : ∀ d, EvenState g (T d))
    (hb : PartitionBounds (fun _ : Unit × Bool => g) (fun i => T i.2)
      (fun _ => 1) (fun _ => 1 / 6)) :
    ∃ l : Fin 6 × Bool → List V, (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, pathCost c r (l a) r) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  let S : Fin 6 × Bool → Finset E := fun a => T a.2
  have hs (e) : copies S e = 6 := by
    obtain ⟨d, hd, hd'⟩ := hu e
    have h (b) : e ∈ T b ↔ b = d := ⟨hd' b, by rintro rfl; exact hd⟩
    rw [copies, Fintype.sum_prod_type]
    simp [S, h]
  have hr (P : Finset E) :
      (∑ a, repairRank g (S a) P) ≤ ∑ e ∈ P, (8 - copies S e) / 2 := by
    choose f hf hcard using fun d => repair_rank_labels hall (T d) P
    have h := hb P (fun a => f a.2) (fun a => hf a.2)
    rw [Fintype.sum_prod_type, Fintype.sum_unique] at h
    simp only [one_mul, hcard, sum_const, nsmul_eq_mul, ← Nat.cast_sum] at h
    have h' : 6 * (∑ d, repairRank g (T d) P) ≤ P.card := by
      exact_mod_cast (show (6 : ℝ) * ↑(∑ d, repairRank g (T d) P) ≤ P.card by linarith)
    simpa [S, Fintype.sum_prod_type, hs] using h'
  obtain ⟨l, hl, hc⟩ := repair_tours (S := S) (b := fun _ => 8) r hall (fun a => he a.2)
    (fun e => by norm_num [hs]) hr
  refine ⟨l, hl, fun c cs cz cn ct => ?_⟩
  have h := hc c cs cz cn ct
  rw [← mul_sum] at h
  rw [graphPoint_cost _ _ _ cs]
  push_cast at h ⊢
  linarith

/-- The same pair of factors gives twelve tours for all metrics. -/
theorem wide_factor_tours (r : V) {T : Bool → Finset E}
    (hu : ∀ e, ∃! d, e ∈ T d) (he : ∀ d, EvenState g (T d))
    (hcut : ∀ d (f : V → Bool), PathSubtour.Nonconstant f →
      (∀ e ∈ T d, f (g e).1 = f (g e).2) → 12 ≤ boundary g f) :
    ∃ l : Fin 6 × Bool → List V, (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, pathCost c r (l a) r) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  have hall : Connected g univ := by
    intro f hf u v
    by_contra h
    have hb := hcut false f ⟨u,v,h⟩ (fun e _ => hf e (mem_univ _))
    simp [boundary, jump, fun e => hf e (mem_univ _)] at hb
  have hpart := partition_of_avoided_cuts (g := g) (k := 12) (by decide) hu
    (fun _ _ => 0) (by simp) (by
      intro d f hf ht
      simpa [boundary, jump, card_filter, ite_not] using hcut d f hf ht)
  have hb : PartitionBounds (fun _ : Unit × Bool => g) (fun i => T i.2)
      (fun _ => 1) (fun _ => 1 / 6) := by norm_num at hpart ⊢; exact hpart
  exact twelve_tours r hall hu he hb

/-- No edge coloring or cyclic order is an input to this bound. -/
theorem quartic_wide (r : V) (hg : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (hw : ∀ f : V → Bool, DenseSide g f false → DenseSide g f true → 12 ≤ boundary g f) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ l : Fin 6 × Bool → List V, (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, pathCost c r (l a) r) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  obtain ⟨T, hu, he, h2⟩ := quartic_factors hg hd hc
  refine ⟨graphPoint_feasible _ (by decide) g hg hd hc, wide_factor_tours r hu he ?_⟩
  intro d f hf ht
  exact hw f (dense_of_factor (h2 d) hf ht false) (dense_of_factor (h2 d) hf ht true)

#print axioms dense_of_factor
#print axioms twelve_tours
#print axioms wide_factor_tours
#print axioms quartic_wide

end RailBridge
