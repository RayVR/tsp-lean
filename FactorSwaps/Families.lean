import FactorSwaps.Packing
import FactorSwaps.Incidences

/-!
# The total charge of components that meet large free parts

The interior edges can separate at most six sets.
An edge to a small part has three units in the boundary of the large part.
The incidence estimate bounds the rest of the charge at its other end.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

variable {I : Type} [Fintype I] {F H : I → Finset V} {L : Finset V} {d : I → Duo}

private theorem split_border (hl : ∀ e, (g e).1 ≠ (g e).2) (hs : A ⊆ L) :
    (border g A).card = (border g A ∩ inside g L).card + ∑ v ∈ Lᶜ, (portsTo g A v).card := by
  have hd : Disjoint A Lᶜ := disjoint_left.mpr fun v hv h => mem_compl.mp h (hs hv)
  have h : border g A \ inside g L = border g A ∩ border g Lᶜ := by
    ext e
    have h₁ : (g e).1 ∈ A → (g e).1 ∈ L := fun hh => hs hh
    have h₂ : (g e).2 ∈ A → (g e).2 ∈ L := fun hh => hs hh
    simp only [mem_sdiff,mem_border,mem_inside,mem_compl,mem_inter]
    tauto
  rw [external_ports hl hd,← h,card_inter_add_card_sdiff]

omit [Fintype V] in
private theorem inside_bound (hc : ∀ i, Closed g D (H i))
    (he : ∀ e ∈ inside g L, separations H (g e).1 (g e).2 ≤ 6) :
    ∑ i, (border g (H i) ∩ inside g L).card ≤
      6 * ((inside g L).filter fun e =>
        (clusters g D L).part (g e).1 ≠ (clusters g D L).part (g e).2).card := by
  have ht (i) : (border g (H i) ∩ inside g L).card =
      ∑ e ∈ inside g L, jump (decide ((g e).1 ∈ H i)) (decide ((g e).2 ∈ H i)) := by
    rw [inter_comm,← filter_mem_eq_inter,card_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : (g e).1 ∈ H i <;> by_cases h' : (g e).2 ∈ H i <;> simp [jump,h,h']
  simp_rw [ht]
  rw [sum_comm,card_filter,mul_sum]
  refine sum_le_sum fun e h => ?_
  change separations H _ _ ≤ _
  split
  · simpa using he e h
  next hh =>
    have h₁ := (mem_inside.mp h).1
    have h₂ := (mem_inside.mp h).2
    have hv := ((clusters g D L).mem_part_iff_part_eq_part h₁ h₂).mpr (not_not.mp hh)
    have hz : separations H (g e).1 (g e).2 = 0 := by
      refine zero_of_flat fun i => ?_
      have hx := (mem_part.mp hv).2.2 (fun v => decide (v ∈ H i))
        fun e he => by simp [(hc i) e (mem_inter.mp he).1]
      simpa using hx.symm
    simp [hz]

omit [Fintype V] in
private theorem outside_at (hg : Quartic g) (hp : Proper g k) (hv : v ∉ L)
    (hs : ∀ i, H i ⊆ F i) (hL : ∀ i, F i ⊆ L)
    (hn : Nested H) (he : ∀ v, multiplicity H v % 2 = multiplicity F v % 2)
    (hm : ∀ z ∈ L, multiplicity F z = 6)
    (hpair : ∀ a ∈ portsTo g L v, ∀ b ∈ portsTo g L v, a ≠ b →
      ∃ i, (k a ∈ (d i).val ∧ k b ∈ (d i).val) ∧ tip g v a ∈ F i ∧ tip g v b ∈ F i) :
    ∑ i, (portsTo g (H i) v).card ≤
      3 * (portsTo g L v).card + extra (portsTo g L v).card +
        2 * ∑ i, if 3 ≤ (portsTo g (H i) v).card then 1 else 0 := by
  have h (e) (he' : e ∈ portsTo g L v) : multiplicity F (tip g v e) = 6 :=
    hm _ ((tip_in hv (mem_inter.mp he').2).mp (mem_inter.mp he').1)
  have hi := incidence_bound hn hs he (ports_inj hp L v) (ports_le hg L v) h hpair
  have hp' (i) := ports_filter (g := g) ((hs i).trans (hL i)) hv
  simp_rw [hp'] at hi
  rw [card_filter] at hi
  refine le_trans (le_of_eq ?_) hi
  simp only [multiplicity,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter,hp']

theorem family_charge (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : PackedCuts g) (hp : Proper g k)
    (hL : ∀ i, F i ⊆ large g D) (hc : ∀ i, Closed g D (F i)) (hn : ∀ i, (F i).Nonempty)
    (hm : ∀ v ∈ large g D, multiplicity F v = 6)
    (he : ∀ e ∈ inside g (large g D), separations F (g e).1 (g e).2 ≤ 6)
    (hpair : ∀ v ∉ large g D, ∀ a ∈ portsTo g (large g D) v,
      ∀ b ∈ portsTo g (large g D) v, a ≠ b →
      ∃ i, (k a ∈ (d i).val ∧ k b ∈ (d i).val) ∧ tip g v a ∈ F i ∧ tip g v b ∈ F i) :
    10 * Fintype.card I ≤ 60 + 3 * (∑ A ∈ (clusters g D (large g D)).parts, (border g A).card)
      + ∑ v ∈ (large g D)ᶜ, extra (portsTo g (large g D) v).card := by
  let L := large g D
  obtain ⟨H,hH,hne,hs,hd,heven⟩ := nested_differences F hn
  have hc' (i) : Closed g D (H i) := by
    intro e ha
    exact flat_of_zero (Nat.eq_zero_of_le_zero ((hd _ _).trans_eq
      (zero_of_flat fun j => hc j e ha))) i
  have hs' (i) : H i ⊆ L := (hs i).trans (hL i)
  have hlow := family_lower hg hl hw hs' hc' hne hH fun v hv =>
    (multiplicity_le hs v).trans_eq (hm v hv)
  have hi := inside_bound (L := L) hc' fun e h => (hd _ _).trans (he e h)
  have ho := sum_le_sum (s := Lᶜ) fun v hv => outside_at hg hp (mem_compl.mp hv)
    hs hL hH heven hm (hpair v (mem_compl.mp hv))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,ports_sum g hl,← mul_sum,sum_comm] at ho
  have hadd : (∑ i, (additions g L (H i)).card) =
      ∑ v ∈ Lᶜ, ∑ i, if 3 ≤ (portsTo g (H i) v).card then 1 else 0 := by
    simp only [additions,card_filter]
    rw [sum_comm]
  have htotal : (∑ i, (border g (H i)).card) =
      (∑ i, (border g (H i) ∩ inside g L).card) +
      ∑ i, ∑ v ∈ Lᶜ, (portsTo g (H i) v).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => split_border hl (hs' i)
  rw [border_sum]
  unfold L at *
  omega

#print axioms family_charge

end
end RailBridge.FactorSwap
