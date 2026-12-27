import CubicLinks.Budget
import TripleLines.Root

/-!
# A shared repair after deletion of the root

Test the links without the link at the root. The three internal
edges at the root use one reserve in each internal color.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq I] {g : E → Option V × Option V} {l : Option V → I}
    {k : E → Fin 4} {w : E → ℝ}

theorem split_prices_of_protected (hg : Quartic g) (hp : Proper g k)
    (ht : ∀ P : Finset E, 2 * (∑ i : Fin 3 × Bool, repairRank g (color (cut k i.1) i.2) P) ≤
      (P \ Paired.star g none).card) (r : V)
    (hw : ∀ e, 0 ≤ w e)
    (C : V → (E → Bool) → ℝ) (hC : ∀ v, StarPrice (Paired.star g (some v)) (C v)) :
    ∃ (a : Fin 4 → E) (x : Fin 3 → E → Bool) (H : Fin 3 → Finset E),
      Ports g a ∧ (∀ j, Parity g (x j)) ∧ (∀ j, cutState (x j ∘ a) = j.succ) ∧
      (∀ j v b, Connected (interior g v) (color (x j) b ∪ H j)) ∧
      (∑ j, (6 * (∑ e ∈ H j, w e) + (∑ v, C v (x j)) - ∑ e, w e)) ≤ 0 := by
  have h := root_rank_of_protected hg hp r (by
    intro Y _ P f hf
    refine le_trans ?_ (ht P)
    exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ =>
      labels_le_repair_rank (connected_of_four_cuts hg.cuts) (f i) (hf i)))
  obtain ⟨H,hH,hcost⟩ := h.repair hg (fun _ => by norm_num) hw
  rw [← mul_sum] at hcost
  exact split_of_repair hp hH (w := w) (by linarith only [hcost]) C hC

theorem Blocks.split_prices (h : Blocks g k l) (ho : Outside g l ∅)
    (hc : SixAcross g k (Paired.star g none)) (r : V)
    (hw : ∀ e, 0 ≤ w e)
    (C : V → (E → Bool) → ℝ) (hC : ∀ v, StarPrice (Paired.star g (some v)) (C v)) :
    ∃ (a : Fin 4 → E) (x : Fin 3 → E → Bool) (H : Fin 3 → Finset E),
      Ports g a ∧ (∀ j, Parity g (x j)) ∧ (∀ j, cutState (x j ∘ a) = j.succ) ∧
      (∀ j v b, Connected (interior g v) (color (x j) b ∪ H j)) ∧
      (∑ j, (6 * (∑ e ∈ H j, w e) + (∑ v, C v (x j)) - ∑ e, w e)) ≤ 0 := by
  apply split_prices_of_protected (h.quartic hc) h.proper _ r hw C hC
  exact h.budget ho (fun j => by rw [h.proper.star,card_empty]; decide) hc

#print axioms split_prices_of_protected
#print axioms Blocks.split_prices

end
end RailBridge.CubicLinks
