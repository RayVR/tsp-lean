import CycleDeficit
import TerminalSearch.Expansion

/-!
# Short circuits and disjoint cyclic shores

The length threshold eleven pays for each free part that induces a forest.
The only other charges are for short circuits and cuts of size below 24
with a circuit on each side.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

/-- A boundary below the forest bound forces an internal circuit. -/
theorem circuit_of_deficit {g : E → V × V} (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {S : Finset V} (hs : S.Nonempty)
    (h : (border g S).card < 2 * S.card + 2) :
    ∃ X, Circuit g X ∧ vertices g X ⊆ S := by
  let A := inside g S
  have hn := hs.card_pos
  have he : S.card ≤ A.card := by
    have := paid_counts hg hl S
    unfold A
    omega
  have ha : A.Nonempty := card_pos.mp (hn.trans_le he)
  have ht : vertices g A ⊆ S := within (Subset.refl _)
  obtain ⟨Y,hY,hy,hEven⟩ := exists_even_subset ha ((card_le_card ht).trans he)
  obtain ⟨X,hX,hc⟩ := contains_circuit hy hEven
  exact ⟨X,hc,(vertices_mono (hX.trans hY)).trans ht⟩

/-- Failure of the circuit condition requires disjoint cyclic shores, short
circuits, or both. The bound is independent of the prices. -/
theorem cyclic_obstruction (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (o : V) (P : Finset E) {n : ℕ} (m : Finset V → ℝ)
    (hm : ∀ B ∈ (clusters (interior g o) (univ \ P) univ).parts, m B ≤ 1/3)
    (he : ∑ B ∈ (clusters (interior g o) (univ \ P) univ).parts, max (6 * m B - 1) 0 ≤ n)
    (hn : let Q := clusters (interior g o) (univ \ P) univ
      ¬ ∃ z : Finset V → ℝ, (∀ B ∈ Q.parts, 0 ≤ z B ∧ z B ≤ 1) ∧
        CircuitPackingBound g Q z (2 + P.card / 6 -
          ∑ B ∈ Q.parts, (2 * z B + (1 - z B) * m B))) :
    ∃ (L : Finset (Finset (Option V))) (K : Finset (Finset E)),
      (L : Set (Finset (Option V))).PairwiseDisjoint id ∧
      (∀ A ∈ L, none ∉ A ∧ (border g A).card < 24 ∧
        (∃ X, Circuit g X ∧ vertices g X ⊆ A) ∧ (∃ X, Circuit g X ∧ vertices g X ⊆ Aᶜ)) ∧
      (K : Set (Finset E)).PairwiseDisjoint id ∧
      (∀ X ∈ K, Circuit g X ∧ X.card < 11) ∧
      196 < 11 * (∑ A ∈ L, (2 * min 11 A.card + 2 - (border g A).card)) +
        12 * (∑ X ∈ K, (11 - X.card)) + 20 * n := by
  let Q := clusters (interior g o) (univ \ P) univ
  obtain ⟨hcomp,h⟩ := circuits_of_failure hg hl o P m hm he hn
  obtain ⟨K,hK,hd,hk⟩ := h 11 (by decide)
  let U (B : Finset V) := B.image some
  let d (B : Finset V) := (border g (U B)).card
  let R := Q.parts.filter fun B => d B < 2 * min 11 B.card + 2
  have size (B) : (U B).card = B.card := card_image_of_injective _ (Option.some_injective V)
  refine ⟨R.image U,K,?_,?_,hd,hK,?_⟩
  · intro A hA B hB hn
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hA
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hB
    have he := Q.disjoint (mem_filter.mp hs).1 (mem_filter.mp ht).1
      (fun hst => hn (congrArg U hst))
    refine disjoint_left.mpr ?_
    rintro (_|v) hv hw <;> simp [U] at hv hw
    exact disjoint_left.mp he hv hw
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨hb,hi⟩ := mem_filter.mp hB
    have hn := (Q.nonempty_of_mem_parts hb).image (some : V → Option V)
    change (border g (U B)).card < _ at hi
    refine ⟨by simp [U],by omega,circuit_of_deficit hg hl hn ?_,hcomp B hb⟩
    rw [size]
    omega
  rw [sum_image (image_injective (Option.some_injective V)).injOn]
  simp only [card_image_of_injective _ (Option.some_injective V)]
  have hsum : 2 * (∑ B ∈ Q.parts, min 11 B.card) + Q.parts.card * 2 ≤
      (∑ B ∈ Q.parts, d B) + ∑ B ∈ R, (2 * min 11 B.card + 2 - d B) := by
    rw [mul_sum,← smul_eq_mul,← sum_const,← sum_add_distrib]
    unfold R
    rw [sum_filter,← sum_add_distrib]
    exact sum_le_sum fun B _ => by split <;> omega
  have hb : (∑ B ∈ Q.parts, d B) ≤ 2 * P.card + 4 := interior_partition_boundary hg o P
  change 196 < 11 * (∑ B ∈ R, (2 * min 11 B.card + 2 - d B)) +
    12 * (∑ X ∈ K, (11 - X.card)) + 20 * n
  change (12 + P.card) * 11 < 12 + 11 * (∑ B ∈ Q.parts, min 11 B.card) +
    11 * Q.parts.card + 10 * n + 6 * ∑ X ∈ K, (11 - X.card) at hk
  omega

#print axioms cyclic_obstruction
end
end RailBridge.Paired
