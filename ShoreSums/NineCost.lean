import ShoreSums.NineRank
import FactorContacts.EightCost

/-!
# Price of an omitted vertex at scale nine

For a vertex with one contact, two edges to high vertices allow
at most two missed rows. This gives the same bound as two contacts
and one missed row.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}

private theorem nine_vertex (hg : Quartic g) (hp : Proper g k) (hv : v ∉ L) (D : Finset E) :
    let p := (portsTo g L v).card
    let h := (portsTo g (near g L 2) v).card
    5 * nineCost p h + 18 * missedFee g D k L v + 18 * conditional p h (27*(2-p)) ≤
      990 + 18 * conditional p h (availableFee g k L v) := by
  dsimp only
  have hc := ports_le hg L v
  have hF := missed_max g D k L v
  have hz := missed_le (D := D) hp hv
  by_cases ha : (portsTo g L v).card < 2
  · have hn := outside_reach.mpr ⟨hv,ha⟩
    have hb := missed_min hp hv D
    have hr : (links g L k v).card ≤ (portsTo g (near g L 2) v).card :=
      card_le_card (filter_subset _ _)
    have hu := ports_together hg hn
    have hm := low_missed hg hp hn D
    have ht : (portsTo g (near g L 2) v).card ≤ 4 := by omega
    interval_cases he : (portsTo g L v).card <;>
      interval_cases h' : (portsTo g (near g L 2) v).card <;>
        norm_num [he,h',nineCost,sideCost,lowCost,conditional,Nat.choose] at hm hb hz hu hr ⊢ <;>
          omega
  have h₂ := Nat.le_of_not_lt ha
  have ht : ¬(portsTo g L v).card + (portsTo g (near g L 2) v).card ≤ 1 := by omega
  rw [conditional,if_neg ht,conditional,if_neg ht]
  interval_cases he : (portsTo g L v).card <;>
    norm_num [he,nineCost,sideCost,lowCost,Nat.choose] at hz ⊢ <;>
      first | omega | rw [hz,card_empty] at hF; omega

theorem mean_nine_vertex (hg : Quartic g) (hG : Girth g 8) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hv : v ∉ L) (D : Finset E) :
    ∑ k : Coloring g, (5 * nineCost (portsTo g L v).card (portsTo g (near g L 2) v).card +
      18 * missedFee g D k.val L v) ≤ 990 * Fintype.card (Coloring g) := by
  have hu := sum_le_sum (s := univ) fun (k : Coloring g) _ => nine_vertex hg k.property hv D
  have ht := conditional_sum hG hl L v
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ] at hu ht ⊢
  omega

#print axioms mean_nine_vertex

end
end RailBridge.FactorSwap
