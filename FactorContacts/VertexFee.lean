import FactorContacts.Missed

/-!
# The charge per outside vertex

The two boundary estimates have weights three and seven at threshold two.
A missed component of size at least ten costs at most eight units per vertex.
The sum of all charges is at most 54 units per vertex.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}

private theorem arm_bound (hg : Quartic g) (hp : Proper g k) (hv : v ∉ reach g L 2)
    (D : Finset E) (he : e ∈ star g v) :
    let P := portsTo g L v
    let H := portsTo g (near g L 2) v
    let Q := if P.card = 1 then links g L k v else H
    let a := 3 - P.card
    (occurrences (missed g D k L v) (k e)).card +
      (if e ∈ P then a else 0) + (if e ∈ H then a else 0) ≤ a + if e ∈ Q then 1 else 0 := by
  intro P H Q a
  have hn := (outside_reach.mp hv).1
  have hw : v ∉ near g L 2 := fun h => hv (mem_union_right _ h)
  by_cases h : e ∈ P
  · have h' : e ∉ H := disjoint_left.mp (disjoint_ports (near_disjoint g L 2) hn hw) h
    rw [port_misses hn h,if_pos h,if_neg h']
    omega
  rw [if_neg h]
  by_cases hh : e ∈ H
  · have ht := tip_large hw hh
    let J := occurrences (missed g D k L v) (k e)
    have hi : J.card ≤ 1 :=
      (card_le_card (show J ⊆ missed g D k L (tip g v e)
        from fun _ hi => missed_tip he hi)).trans (missed_near hg hp ht)
    have hq : 0 < J.card → e ∈ Q := by
      intro hpos
      obtain ⟨i,hi⟩ := card_pos.mp hpos
      unfold Q
      split
      next hc => exact mem_filter.mpr ⟨hh,edge_overlap hp hn hc he ht hi⟩
      exact hh
    rw [if_pos hh]
    change J.card + 0 + a ≤ _
    by_cases hpos : 0 < J.card
    · rw [if_pos (hq hpos)]; omega
    omega
  rw [if_neg hh,add_zero,add_zero]
  exact (edge_misses hp hn h he).trans (Nat.le_add_right _ _)

theorem low_missed (hg : Quartic g) (hp : Proper g k) (hv : v ∉ reach g L 2) (D : Finset E) :
    let p := (portsTo g L v).card
    let h := (portsTo g (near g L 2) v).card
    let r := (links g L k v).card
    let z := (missed g D k L v).card
    2 * z + p * (3 - p) + h * (3 - p) ≤ 4 * (3 - p) + if p = 1 then r else h := by
  let P := portsTo g L v
  let H := portsTo g (near g L 2) v
  let Q := if P.card = 1 then links g L k v else H
  have hp' : P ⊆ star g v := inter_subset_right
  have hh : H ⊆ star g v := inter_subset_right
  have hq : Q ⊆ star g v := by
    unfold Q
    split
    · exact (filter_subset _ _).trans hh
    exact hh
  have hs := sum_le_sum (s := star g v) fun e he => arm_bound hg hp hv D he
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,occurrences_sum hp,
    ← sum_filter,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr hp',inter_eq_right.mpr hh,inter_eq_right.mpr hq] at hs
  simp only [sum_const,smul_eq_mul,mul_one,hg.degree] at hs
  simpa only [P,H,Q,apply_ite Finset.card] using hs

def cutFee (p h : ℕ) : ℕ :=
  10 * sideCost 6 p + 5 * sideCost 4 p + 5 * sideCost 3 p +
    3 * sideCost 2 p + 7 * lowCost p h

theorem vertex_fee (hg : Quartic g) (hp : Proper g k) (hv : v ∉ L) (D : Finset E) :
    let p := (portsTo g L v).card
    let h := (portsTo g (near g L 2) v).card
    let r := (links g L k v).card
    cutFee p h + 8 * (missed g D k L v).card ≤ 54 + 20 * linkSaving p r := by
  dsimp only
  have hc := ports_le hg L v
  have hz := missed_le (D := D) hp hv
  by_cases ha : (portsTo g L v).card < 2
  · have hn := outside_reach.mpr ⟨hv,ha⟩
    have hr : (links g L k v).card ≤ (portsTo g (near g L 2) v).card :=
      card_le_card (filter_subset _ _)
    have hu := ports_together hg hn
    have hm := low_missed hg hp hn D
    interval_cases he : (portsTo g L v).card <;>
      norm_num [he,cutFee,sideCost,lowCost,linkSaving] at hm hz ⊢ <;> (try split_ifs) <;> omega
  have h₂ := Nat.le_of_not_lt ha
  interval_cases he : (portsTo g L v).card <;>
    norm_num [he,cutFee,sideCost,lowCost,linkSaving,Nat.choose] at hz ⊢ <;> first | omega | rw [hz,card_empty]; decide

#print axioms vertex_fee

end
end RailBridge.FactorSwap
