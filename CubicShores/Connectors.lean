import CubicShores.MatchingCuts
import RepairLaw
import PartitionCharge

/-!
# Three connections with three spare edges

After contraction of the free edges, each nontrivial partition into
t blocks has at least 3t edges between blocks. Keep any three edges
in reserve. The integral repair theorem packs three connections on
the remaining edges.
-/

namespace CubicShores
open Finset RailBridge

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {g : E → V × V}

theorem pack_three (hall : Connected g univ) (S D : Finset E)
    (hd : D.card ≤ 3)
    (h₆ : ∀ f, PathSubtour.Nonconstant f →
      (∀ e ∈ S, f (g e).1 = f (g e).2) → 6 ≤ boundary g f) :
    ∃ F : Fin 3 → Finset E, (∀ j, Connected g (S ∪ F j)) ∧
      ∀ e, (∑ j, if e ∈ F j then 1 else 0) ≤ if e ∈ D then 0 else 1 := by
  apply repair_pack (g := fun _ : Fin 3 => g) (S := fun _ => S)
    (b := fun e => if e ∈ D then 0 else 1) (fun _ => hall)
  intro P
  obtain ⟨l,hl,hr⟩ := repair_rank_labels hall S P
  have hs : (∑ e ∈ P, if e ∈ D then 0 else 1 : ℕ) = (P \ D).card := by
    rw [show P \ D = P.filter (fun e => e ∉ D) by ext; simp,card_filter]
    simp [ite_not]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← hr,hs]
  by_cases ht : 1 < (univ.image l).card
  · have hb := partition_edges g l 6 (fun _ => 0) (fun j hj ho => by
      obtain ⟨u,_,hu⟩ := mem_image.mp hj
      obtain ⟨v,hv⟩ := ho
      have hh := h₆ (fun x => decide (l x = j)) ⟨u,v,by simp [hu,hv]⟩ (by
        intro e he
        simp only [hl e (.inl he)])
      rw [card_filter]
      simpa [boundary,jump,ne_eq,ite_not] using hh) ht
    simp only [sum_const_zero,add_zero] at hb
    have hle := card_le_card (show univ.filter (fun e => l (g e).1 ≠ l (g e).2) ⊆ P from
      fun e he => Classical.byContradiction fun hn => (mem_filter.mp he).2 (hl e (.inr hn)))
    have ha := card_sdiff_add_card_inter P D
    have hc := card_le_card (inter_subset_right : P ∩ D ⊆ D)
    omega
  omega

end CubicShores
