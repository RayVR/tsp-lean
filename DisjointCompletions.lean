import BridgeExchange
import DeficitPartition

/-!
# Disjoint completions

Each of two edge sets connects the graph with all reserve edges.
Their union is connected. If one edge can replace each loss from
the reserve to connect it, the sets can split the reserve.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I E : Type} [Fintype E] [DecidableEq E]

/-- The two edge sets can use disjoint parts of the reserve for connectivity. -/
theorem disjoint_completions {ends : E → I × I} (X Y D : Finset E)
    (hxy : Connected ends (X ∪ Y)) (hx : Connected ends (X ∪ D))
    (hy : Connected ends (Y ∪ D))
    (hjoin : ∀ b ∈ D, ∃ e, Connected ends (insert e (D.erase b))) :
    ∃ F ⊆ D, Connected ends (X ∪ F) ∧ Connected ends (Y ∪ (D \ F)) := by
  classical
  let one : E → ℝ := fun _ => 1
  have hn : ∀ e, 0 ≤ one e := fun _ => zero_le_one
  have hall := connected_mono hxy (subset_univ _)
  choose F hF hfee using fun A => fee_attained (w := one) (X := A) hall
  let d := fun A Z => (F (A ∪ Z)).card
  have hd (A Z : Finset E) : (d A Z : ℝ) = fee ends one (A ∪ Z) := by
    rw [hfee]
    simp [d, one]
  have hs (A P Q Z : Finset E) (hpq : P ⊆ Q) :
      d A (P ∪ Z) + d A Q ≤ d A P + d A (Q ∪ Z) := by
    have hw := fee_union (w := one) hall (A ∪ P) (A ∪ Q) Z (union_subset_union Subset.rfl hpq)
    rw [union_assoc, union_assoc A Q, ← hd, ← hd, ← hd, ← hd] at hw
    exact_mod_cast hw
  have hc (A Z : Finset E) (hz : d A Z = 0) : Connected ends (A ∪ Z) := by
    have hz' : F (A ∪ Z) = ∅ := card_eq_zero.mp hz
    simpa only [hz', union_empty] using hF (A ∪ Z)
  have hb (Z : Finset E) (hz : Z ⊆ D) : d X Z + d Y Z ≤ (D \ Z).card := by
    suffices (d X Z : ℝ) + d Y Z ≤ ((D \ Z).card : ℝ) by exact_mod_cast this
    rw [hd, hd]
    by_cases heq : Z = D
    · subst Z
      simp [fee_zero hx hn, fee_zero hy hn]
    obtain ⟨b, hb⟩ := sdiff_nonempty.mpr (show ¬D ⊆ Z from fun h => heq (Subset.antisymm hz h))
    obtain ⟨e, he⟩ := hjoin b (mem_sdiff.mp hb).1
    have hs' := fee_union (w := one) hall Z (X ∪ Z) Y subset_union_right
    have hfull : Connected ends (X ∪ Z ∪ Y) :=
      connected_mono hxy (union_subset_union subset_union_left Subset.rfl)
    rw [fee_zero hfull hn, add_zero, union_comm Z Y, add_comm] at hs'
    apply hs'.trans
    have hconn : Connected ends (Z ∪ insert e ((D \ Z).erase b)) := by
      apply connected_mono he
      intro j hj
      simp only [mem_insert, mem_union, mem_erase, mem_sdiff] at hj ⊢
      tauto
    apply (fee_le hall hconn).trans
    simp only [one, sum_const, nsmul_eq_mul, mul_one]
    have hcard := card_insert_le e ((D \ Z).erase b)
    rw [card_erase_of_mem hb] at hcard
    have hpos := card_pos.mpr (show (D \ Z).Nonempty from ⟨b, hb⟩)
    exact_mod_cast (show (insert e ((D \ Z).erase b)).card ≤ (D \ Z).card by omega)
  obtain ⟨R, hr, hrx, hry⟩ := deficit_partition D (d X) (d Y) (hs X) (hs Y) hb
  exact ⟨R, hr, hc X R hrx, hc Y _ hry⟩

#print axioms disjoint_completions

end
end RailBridge
