import BridgeExchange
import Mathlib.Data.Finset.Max

/-!
# One unit of an integral budget

If some tight set contains a given edge, use the smallest such set.
One state needs this edge in all tight sets that contain it.
-/

namespace RailBridge

open Finset

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
  {d : I → Finset E → ℕ} {b : E → ℕ}

omit [Fintype E] in
private theorem tight_inter (hmod : ∀ i P Q, d i P + d i Q ≤ d i (P ∪ Q) + d i (P ∩ Q))
    (h : ∀ P, (∑ i, d i P) ≤ ∑ e ∈ P, b e) {P Q : Finset E}
    (hP : (∑ i, d i P) = ∑ e ∈ P, b e)
    (hQ : (∑ i, d i Q) = ∑ e ∈ Q, b e) :
    (∑ i, d i (P ∩ Q)) = ∑ e ∈ P ∩ Q, b e := by
  have hu := sum_le_sum (s := univ) fun i _ => hmod i P Q
  rw [sum_add_distrib, sum_add_distrib, hP, hQ, ← sum_union_inter] at hu
  exact le_antisymm (h _) (by have := h (P ∪ Q); omega)

theorem repair_spend [Nonempty I]
    (hmod : ∀ i P Q, d i P + d i Q ≤ d i (P ∪ Q) + d i (P ∩ Q))
    (h : ∀ P, (∑ i, d i P) ≤ ∑ e ∈ P, b e) {e : E} (he : 0 < b e) :
    ∃ i, ∀ Q : Finset E, e ∈ Q → (∑ j, d j Q) = ∑ f ∈ Q, b f →
      d i (Q.erase e) < d i Q := by
  classical
  let C := univ.filter fun P : Finset E => e ∈ P ∧ (∑ i, d i P) = ∑ f ∈ P, b f
  by_cases hC : C.Nonempty
  · obtain ⟨P, hmem, hmin⟩ := exists_min_image C Finset.card hC
    obtain ⟨heP, hP⟩ := (mem_filter.mp hmem).2
    have hdrop : (∑ i, d i (P.erase e)) < ∑ i, d i P := by
      have := h (P.erase e)
      have hdel := P.sum_erase_add b heP
      omega
    obtain ⟨i, _, hi⟩ := exists_lt_of_sum_lt hdrop
    refine ⟨i, fun Q heQ hQ => ?_⟩
    have hPQ : P ∩ Q ∈ C := mem_filter.mpr ⟨mem_univ _, mem_inter.mpr ⟨heP, heQ⟩,
      tight_inter hmod h hP hQ⟩
    have hsub : P ⊆ Q := inter_eq_left.mp
      (eq_of_subset_of_card_le inter_subset_left (hmin _ hPQ))
    have hu : P ∪ Q.erase e = Q := by
      ext x
      by_cases hx : x = e
      · simp [hx, heP, heQ]
      · simp [hx]
        exact fun hp => hsub hp
    have hi' := hmod i P (Q.erase e)
    rw [hu, inter_erase, inter_eq_left.mpr hsub] at hi'
    omega
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i, fun Q heQ hQ => False.elim (hC ⟨Q, mem_filter.mpr ⟨mem_univ _, heQ, hQ⟩⟩)⟩

#print axioms repair_spend

end RailBridge
