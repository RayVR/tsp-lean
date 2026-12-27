import FactorContacts.Attachments

/-!
# The vertices with no contacts

A neighbor with one contact excludes one more occurrence of the edge.
A neighbor with two or more contacts excludes at least two occurrences.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {e : E} {B : Finset V}
    {w : V}

theorem near_single (g : E → V × V) (L : Finset V) :
    Disjoint (near g L 2) (oneContact g L) := by
  refine disjoint_left.mpr fun v h h' => ?_
  have := (in_near.mp h).2
  have := (in_single.mp h').2
  omega

private theorem no_degree (hg : Quartic g) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hv : v ∈ noContact g L)
    (D : Finset E) (he : e ∈ star g v) :
    (occurrences (missed g D k L v) (k e)).card +
      (if e ∈ portsTo g (near g L 2) v then 2 else 0) +
      (if e ∈ portsTo g (oneContact g L) v then 1 else 0) ≤ 3 := by
  obtain ⟨hn,hzero⟩ := in_none.mp hv
  have h0 : v ∉ near g L 2 := fun h => by have := (in_near.mp h).2; omega
  have h1 : v ∉ oneContact g L := fun h => by have := (in_single.mp h).2; omega
  have hu : e ∉ portsTo g L v := fun h => by
    have := card_pos.mpr ⟨e,h⟩
    omega
  have htip : e ∈ star g (tip g v e) := by
    rcases star_tip he with h|h
    · have hs := star_right hl e
      rwa [h] at hs
    have hs := star_left hl e
    rwa [h] at hs
  have hu' : e ∉ portsTo g L (tip g v e) :=
    fun h => hu (mem_inter.mpr ⟨(mem_inter.mp h).1,he⟩)
  let I := occurrences (missed g D k L v) (k e)
  have hh : I ⊆ missed g D k L (tip g v e) := fun _ hi => missed_tip he hi
  by_cases ha : e ∈ portsTo g (near g L 2) v
  · have hle := (card_le_card hh).trans (missed_near hg hp (tip_large h0 ha))
    have hb : e ∉ portsTo g (oneContact g L) v :=
      disjoint_left.mp (disjoint_ports (near_single g L) h0 h1) ha
    rw [if_pos ha,if_neg hb]
    unfold I at hle
    omega
  rw [if_neg ha]
  by_cases hb : e ∈ portsTo g (oneContact g L) v
  · obtain ⟨hw,hc⟩ := in_single.mp (tip_large h1 hb)
    have hs : I ⊆ occurrences (missed g D k L (tip g v e)) (k e) :=
      fun _ hi => mem_filter.mpr ⟨hh hi,(mem_filter.mp hi).2⟩
    have hle := (card_le_card hs).trans (edge_misses hp hw hu' htip)
    unfold I at hle
    rw [if_pos hb]
    omega
  rw [if_neg hb]
  have := edge_misses (D := D) hp hn hu he
  omega

theorem no_missed (hg : Quartic g) (hp : Proper g k)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hv : v ∈ noContact g L) (D : Finset E) :
    2 * (missed g D k L v).card + 2 * (portsTo g (near g L 2) v).card +
      (portsTo g (oneContact g L) v).card ≤ 12 := by
  have hu := sum_le_sum (s := star g v) fun e he => no_degree hg hp hl hv D he
  rw [sum_add_distrib,sum_add_distrib,occurrences_sum hp,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr
      (show portsTo g (near g L 2) v ⊆ star g v from inter_subset_right),
    inter_eq_right.mpr (show portsTo g (oneContact g L) v ⊆ star g v from inter_subset_right),
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,hg.degree] at hu
  omega

theorem no_ports (hg : Quartic g) (hv : v ∈ noContact g L) :
    (portsTo g (near g L 2) v).card + (portsTo g (oneContact g L) v).card ≤ 4 := by
  have hz := (in_none.mp hv).2
  have h0 : v ∉ near g L 2 := fun h => by have := (in_near.mp h).2; omega
  have h1 : v ∉ oneContact g L := fun h => by have := (in_single.mp h).2; omega
  have hs : portsTo g (near g L 2) v ∪ portsTo g (oneContact g L) v ⊆ star g v :=
    union_subset inter_subset_right inter_subset_right
  have hu := card_le_card hs
  rw [card_union_of_disjoint (disjoint_ports (near_single g L) h0 h1),hg.degree] at hu
  exact hu

#print axioms no_missed

end
end RailBridge.FactorSwap
