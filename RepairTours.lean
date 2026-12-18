import RepairLaw
import ParityBudget

/-!
# A fixed number of tours from even subsets

A repair uses two edge copies. Use the integer part of half the remaining
capacity on each edge. The rank inequalities give one tour for each state.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : I → Finset E} {b : E → ℕ}

theorem copies_price (F : I → Finset E) (w : E → ℝ) :
    (∑ i, ∑ e ∈ F i, w e) = ∑ e, (copies F e : ℝ) * w e := by
  have hu (e : E) : (copies F e : ℝ) = Use (fun _ => 1) F e := by
    simp [copies, Use, Nat.cast_sum]
  simp only [hu, use_price, one_mul]

theorem repair_iff (hall : Connected g univ) :
    ((∀ e, copies S e ≤ b e) ∧
      ∀ P, (∑ i, repairRank g (S i) P) ≤ ∑ e ∈ P, (b e - copies S e) / 2) ↔
    ∃ F : I → Finset E, (∀ i, Connected g (S i ∪ F i)) ∧
      ∀ e, copies S e + 2 * copies F e ≤ b e := by
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨F, hF, hu⟩ := repair_pack (g := fun _ => g) (fun _ => hall)
      (b := fun e => (b e - copies S e) / 2) (S := S) hr
    refine ⟨F, hF, fun e => ?_⟩
    have ht : copies F e ≤ (b e - copies S e) / 2 := hu e
    have := hc e
    omega
  · rintro ⟨F, hF, hu⟩
    refine ⟨fun e => le_trans (Nat.le_add_right _ _) (hu e), fun P => ?_⟩
    calc
      _ ≤ ∑ i, (F i ∩ P).card :=
        sum_le_sum fun i _ => repair_rank_le hall (hF i) P
      _ = ∑ e ∈ P, copies F e := (copies_sum F P).symm
      _ ≤ _ := sum_le_sum fun e _ => by have := hu e; omega

variable [Fintype V] [DecidableEq V] [Nontrivial V]

theorem repair_tours (r : V) (hall : Connected g univ)
    (he : ∀ i, EvenState g (S i)) (hc : ∀ e, copies S e ≤ b e)
    (hr : ∀ P, (∑ i, repairRank g (S i) P) ≤ ∑ e ∈ P, (b e - copies S e) / 2) :
    ∃ l : I → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ i, pathCost c r (l i) r) ≤ ∑ e, (b e : ℝ) * c (g e).1 (g e).2 := by
  obtain ⟨F, hF, hu⟩ := (repair_iff hall).mp ⟨hc, hr⟩
  choose l hl hcost using fun i => parity_completion_tour r (he i) (hF i)
  refine ⟨l, hl, fun c hs hd hn htri => ?_⟩
  let w := fun e => c (g e).1 (g e).2
  calc
    _ ≤ ∑ i, ((∑ e ∈ S i, w e) + 2 * ∑ e ∈ F i, w e) :=
      sum_le_sum fun i _ => hcost i c hs hd htri
    _ = ∑ e, ((copies S e : ℝ) + 2 * copies F e) * w e := by
      rw [sum_add_distrib, ← mul_sum, copies_price, copies_price, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast hu e) (hn _ _)

#print axioms repair_iff
#print axioms repair_tours

end
end RailBridge
