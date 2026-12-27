import FactorContacts.Attachments

/-!
# Cost of the added part of a region

An edge that occurs in two rows that miss all large parts can
leave the added part only at a vertex with no contacts.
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

private theorem edge_count (hs : Separated L (labels g D k) 2 f) (hg : Quartic g)
    (hp : Proper g k) (hv : v ∈ extraRegion g D k L f B) (he : e ∈ star g v) :
    (occurrences (missed g D k L v) (k e)).card +
      (if e ∈ portsTo g L v then 1 else 0) +
      (if e ∈ portsTo g (extraRegion g D k L f B)ᶜ v then 1 else 0) ≤
      2 + if e ∈ portsTo g (noContact g L) v then 1 else 0 := by
  obtain ⟨hn,hp1,_⟩ := in_attached.mp (mem_filter.mp hv).1
  by_cases h : e ∈ portsTo g L v
  · rw [port_misses hn h,if_pos h]
    split_ifs <;> omega
  rw [if_neg h,add_zero]
  have hu := edge_misses (D := D) hp hn h he
  by_cases ht : e ∈ portsTo g (extraRegion g D k L f B)ᶜ v
  · rw [if_pos ht]
    by_cases hh : 2 ≤ (occurrences (missed g D k L v) (k e)).card
    · have hno := (hs.double_link hg hp hv he h hh).resolve_right
        (mem_compl.mp (tip_large (show v ∉ (extraRegion g D k L f B)ᶜ from fun h => mem_compl.mp h hv) ht))
      have hv' : v ∉ noContact g L := fun h' => by
        have := (in_none.mp h').2
        omega
      have hh' : e ∈ portsTo g (noContact g L) v :=
        mem_inter.mpr ⟨(tip_in hv' he).mpr hno,he⟩
      rw [if_pos hh']
      omega
    omega
  rw [if_neg ht]
  omega

private theorem added_degree (hs : Separated L (labels g D k) 2 f) (hg : Quartic g)
    (hp : Proper g k) (hv : v ∈ extraRegion g D k L f B) :
    (portsTo g (extraRegion g D k L f B)ᶜ v).card + 2 * (missed g D k L v).card ≤
      7 + (portsTo g (noContact g L) v).card := by
  have hu := sum_le_sum (s := star g v) fun e he => edge_count hs hg hp hv he
  have h (A : Finset V) : (∑ e ∈ star g v, if e ∈ portsTo g A v then 1 else 0) =
      (portsTo g A v).card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show portsTo g A v ⊆ star g v from inter_subset_right)]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,occurrences_sum hp,h,h,h,
    sum_const,smul_eq_mul,hg.degree] at hu
  have := (in_attached.mp (mem_filter.mp hv).1).2.1
  omega

private theorem to_region (hs : Separated L (labels g D k) 2 f)
    (hp : Proper g k) (hv : v ∈ extraRegion g D k L f B) :
    1 + (portsTo g (near g L 2) v).card ≤ (portsTo g (region g L 2 f B) v).card := by
  have ho : v ∉ reach g L 2 := fun h => disjoint_left.mp (extra_disjoint _ _ _ _ _ _) h hv
  obtain ⟨hv,hb⟩ := mem_filter.mp hv
  obtain ⟨hn,hc,_⟩ := in_attached.mp hv
  have hi : portsTo g (reach g L 2) v ⊆ portsTo g (region g L 2 f B) v := by
    intro e he
    have he' := (mem_inter.mp he).2
    have ht := (hs.attached_link hp hv he).trans hb
    exact mem_inter.mpr ⟨(tip_in (fun h => ho (in_region.mp h).1) he').mpr
      (in_region.mpr ⟨tip_large ho he,ht⟩),he'⟩
  apply le_trans _ (card_le_card hi)
  unfold reach
  rw [split_ports ho,card_union_of_disjoint (disjoint_ports (near_disjoint g L 2) hn
    (fun h => ho (mem_union_right _ h))),hc]

def credit (g : E → V × V) (D : Finset E) (k : E → Fin 4) (L : Finset V) (v : V) : ℕ :=
  2 * (1 + (portsTo g (near g L 2) v).card) + 2 * (missed g D k L v).card

theorem extra_cut (hs : Separated L (labels g D k) 2 f) (hg : Quartic g)
    (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2) (B : Finset V) :
    let K := extraRegion g D k L f B
    let R := region g L 2 f B
    (border g (R ∪ K)).card + (∑ v ∈ K, credit g D k L v) ≤
      (border g R).card + (∑ v ∈ K, (7 + (portsTo g (noContact g L) v).card)) := by
  let K := extraRegion g D k L f B
  let R := region g L 2 f B
  have hd : Disjoint R K :=
    (extra_disjoint g D k L f B).mono_left (region_subset _ _ _ _ _)
  have hborder := border_union g hd
  rw [← external_ports hl hd] at hborder
  have h1 := sum_le_sum (s := K) fun v hv => to_region hs hp hv
  have h2 := sum_le_sum (s := K) fun v hv => added_degree hs hg hp hv
  have hc : Disjoint Kᶜ K := disjoint_left.mpr fun _ h => mem_compl.mp h
  rw [sum_add_distrib,external_ports hl hc,border_compl,inter_self] at h2
  dsimp only
  simp only [credit,sum_add_distrib,← mul_sum] at *
  unfold R K at *
  omega

end
end RailBridge.FactorSwap
