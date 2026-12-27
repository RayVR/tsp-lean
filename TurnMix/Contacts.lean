import TurnMix.Internal
import CycleMixtures.Exits

/-!
# Exits from a region in one factor

For each component that misses the region, count its vertices.
A component that meets the region has two units per outside city
to pay for all its exits.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

private theorem contacts_le (g : E → V × V) (X : Finset E) (L : Finset V) :
    ((clusters g X univ).parts.filter fun A => (A ∩ L).Nonempty).card ≤
      (clusters g X L).parts.card := by
  let f (A : Finset V) := if h : A.Nonempty then cell g X h.choose else ∅
  refine card_le_card_of_surjOn f ?_
  intro A ha
  obtain ⟨hh,v,hv⟩ := mem_filter.mp ha
  obtain ⟨h₀,h₁⟩ := mem_inter.mp hv
  let B := (clusters g X L).part v
  have hb : B ∈ (clusters g X L).parts := (clusters g X L).part_mem.mpr h₁
  have hn : B.Nonempty := (clusters g X L).nonempty_of_mem_parts hb
  have ht : hn.choose ∈ A := by
    have hw : hn.choose ∈ (clusters g X L).part v := hn.choose_spec
    have h := (mem_part.mp hw).2.2 (fun u => decide (u ∈ A))
      (fun e he => by simp [part_closed hh e (mem_inter.mp he).1])
    simpa [h₀] using h
  refine ⟨B,hb,?_⟩
  rw [show f B = cell g X hn.choose from dif_pos hn]
  exact (clusters g X univ).part_eq_of_mem hh ht

theorem factor_contacts {n : ℕ} (hG : Girth g n) (hX : Two g X)
    (D : Finset E) (L : Finset V) :
    2*n * (clusters g (X ∪ D) univ).parts.card + (X ∩ border g L).card ≤
      2*n * (clusters g (X ∪ D) L).parts.card + 2 * Lᶜ.card := by
  let P := clusters g (X ∪ D) univ
  let H := P.parts.filter fun A => (A ∩ L).Nonempty
  let m (e) := P.part (g e).1
  let C := X ∩ border g L
  have step (A) (ha : A ∈ P.parts) :
      2*n + (C.filter fun e => m e = A).card ≤
        (if A ∈ H then 2*n else 0) + 2 * (A \ L).card := by
    have ht : Closed g X A := (part_closed ha).restrict subset_union_left
    have he : C.filter (fun e => m e = A) ⊆ X ∩ border g (A ∩ L) := by
      intro e he
      obtain ⟨hh,heq⟩ := mem_filter.mp he
      obtain ⟨hx,hb⟩ := mem_inter.mp hh
      have h₁ : (g e).1 ∈ A := heq ▸ P.mem_part_self.mpr (mem_univ _)
      have h₂ := (ht _ hx).mp h₁
      exact mem_inter.mpr ⟨hx,mem_border.mpr (by simpa [h₁,h₂] using mem_border.mp hb)⟩
    by_cases hh : (A ∩ L).Nonempty
    · rw [if_pos (show A ∈ H from mem_filter.mpr ⟨ha,hh⟩)]
      refine Nat.add_le_add_left ((card_le_card he).trans ?_) _
      have hu := exits_le (B := A ∩ L) hX inter_subset_left ht
      rwa [show A \ (A ∩ L) = A \ L by ext; simp] at hu
    have h0 := not_nonempty_iff_eq_empty.mp hh
    have hk := card_le_card he
    rw [h0,show border g ∅ = ∅ by ext; simp [mem_border],inter_empty,card_empty] at hk
    have hs := card_sdiff_add_card_inter A L
    have := hG.lower hX (P.nonempty_of_mem_parts ha) ht
    rw [h0,card_empty] at hs
    omega
  have h := sum_le_sum step
  have hC : C.card = ∑ A ∈ P.parts, (C.filter fun e => m e = A).card :=
    card_eq_sum_card_fiberwise (fun e _ => P.part_mem.mpr (mem_univ _))
  have hs : ∑ A ∈ P.parts, (A \ L).card = Lᶜ.card := by
    have hd : ∀ A : Finset V, A \ L = A.filter fun v => v ∉ L := by intro A; ext; simp
    simp_rw [hd,card_filter]
    unfold P
    rw [sum_parts,← card_filter]
    congr 1
    ext
    simp
  have hh : H ⊆ P.parts := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← hC,← mul_sum (f := fun A => (A \ L).card),hs,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hh,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm H.card,
    mul_comm P.parts.card] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (contacts_le g (X ∪ D) L)) _)

#print axioms factor_contacts

end
end RailBridge.FactorSwap
