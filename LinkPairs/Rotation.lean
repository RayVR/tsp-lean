import LinkPairs.Walks
import TurnMix.Changes

/-!
# Twelve lists of changes

The capacities on selected edges include no repairs.
The comparison counts work for all prices and columns.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank FactorSwap Subdivision Subdivision.LineCore Chords
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
    {Z : Finset (I × Bool)}
open scoped Classical

theorem TwelveTurns.rotation (h : TwelveTurns (edge R) Z) (hR : ∀ p, p.1 ≠ (R p).1) :
    ∃ f : Fin 12 → I × Bool → ℕ, SplitRows (k := 4) R 2 f ∧ (∀ i, portTotal R f i = 8) ∧
      ∀ e, (∑ j, f j e) ≤ if e ∈ Z then 6 else 8 := by
  obtain ⟨f,he,hc,hu,hb,ht⟩ := h
  have hq (v) : (univ.filter fun j =>
      Odd (f j (v,false) + f j (R.symm (v,false)))).card = 8 := by
    obtain ⟨ha,hb,hn⟩ := rotation_pair hR v
    exact ht v _ _ ha hb hn
  obtain ⟨hf,hp⟩ := split_of_turns (m := 4) hR he hc hu
    (fun p => (hb p).trans (by split <;> decide)) hq
  exact ⟨f,hf,hp,hb⟩

theorem saved_sum {E : Type} [Fintype E] [DecidableEq E] (Z : Finset E) (w : E → ℝ) :
    (∑ p, (↑(if p ∈ Z then 6 else 8 : ℕ) : ℝ) * w p) =
      8 * ∑ p, w p - 2 * ∑ p ∈ Z, w p := by
  rw [show ∑ p ∈ Z, w p = ∑ p, if p ∈ Z then w p else 0 by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]]
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases he : p ∈ Z <;> norm_num [he]
  ring

theorem TwelveTurns.changes [Nonempty I] (h : TwelveTurns (edge R) Z)
    (hR : ∀ p, p.1 ≠ (R p).1) (hr : Single R) :
    ∃ D : Fin 12 → Finset I, (∀ i, (univ.filter fun j => i ∈ D j).card = 8) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ 8 * ∑ p, w p - 2 * ∑ p ∈ Z, w p := by
  obtain ⟨f,hf,ht,hb⟩ := h.rotation hR
  obtain ⟨D,hD,hc⟩ := changes_with_load (m := 4) (B := fun p => if p ∈ Z then 6 else 8)
    hR hf ht hb hr
  refine ⟨D,hD,fun U hU w hp => (hc U hU w hp).trans ?_⟩
  exact (saved_sum Z w).le

#print axioms TwelveTurns.rotation
#print axioms TwelveTurns.changes

end
end RailBridge.SixBlock
