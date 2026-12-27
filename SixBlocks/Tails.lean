import TerminalSearch.Contacts
import TripleLines.Rows
import Mathlib.Combinatorics.Hall.Basic

/-!
# Prescribed tail counts on edges at a block
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V}

/-- Assign the edges of a pool to their ends in the block.
The number of assignments to each city is prescribed. -/
theorem tails (g : E → V × V) (P : Finset E) (d : V → ℕ)
    (ht : ∑ v ∈ S, d v = P.card)
    (hh : ∀ A ⊆ S, (∑ v ∈ A, d v) ≤ (P ∩ contacts g A).card) :
    ∃ t : E → V, (∀ e ∈ P, t e ∈ S ∧ e ∈ star g (t e)) ∧
      ∀ v ∈ S, (P.filter fun e => t e = v).card = d v := by
  let D := fun v => Fin (d v)
  let T := S.sigma fun v => (univ : Finset (D v))
  let R (i : T) := P ∩ star g i.val.1
  have hc : Fintype.card T = P.card := by simp [T,D,ht]
  have hall (B : Finset T) : B.card ≤ (B.biUnion R).card := by
    let A := B.image fun i => i.val.1
    have ha : A ⊆ S := image_subset_iff.mpr fun i _ => (mem_sigma.mp i.property).1
    have h₁ : B.card ≤ ∑ v ∈ A, d v := by
      have hsub : B.image Subtype.val ⊆ A.sigma (fun v => (univ : Finset (D v))) :=
        image_subset_iff.mpr fun i hi =>
          mem_sigma.mpr ⟨mem_image_of_mem (fun x : T => x.val.1) hi,mem_univ _⟩
      simpa only [card_image_of_injective _ Subtype.val_injective,card_sigma,card_univ,D,
        Fintype.card_fin] using card_le_card hsub
    refine (h₁.trans (hh A ha)).trans (card_le_card ?_)
    intro e he
    obtain ⟨hp,hv⟩ := mem_inter.mp he
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hp,he⟩⟩
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_exists_injective R).mp hall
  let a (i : T) : P := ⟨f i,(mem_inter.mp (hs i)).1⟩
  have hi : Function.Injective a := fun _ _ he => hf (congrArg Subtype.val he)
  let ρ : T ≃ P := Equiv.ofBijective a
    ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hi,by simpa using hc⟩)
  let t (e : E) := if he : e ∈ P then (ρ.symm ⟨e,he⟩).val.1 else (g e).1
  have ht' (i : T) : t (ρ i).val = i.val.1 := by simp [t]
  refine ⟨t,fun e he => ?_,fun v hv => ?_⟩
  · obtain ⟨i,hi⟩ := ρ.surjective ⟨e,he⟩
    have he' : (ρ i).val = e := congrArg Subtype.val hi
    rw [← he',ht']
    exact ⟨(mem_sigma.mp i.property).1,(mem_inter.mp (hs i)).2⟩
  rw [card_filter,← sum_attach P]
  change (∑ e : P, if t e.val = v then 1 else 0 : ℕ) = d v
  rw [← Equiv.sum_comp ρ]
  simp_rw [ht']
  change (∑ i ∈ T.attach, if i.val.1 = v then 1 else 0 : ℕ) = d v
  rw [sum_attach T (fun i => if i.1 = v then 1 else 0)]
  unfold T
  rw [sum_sigma,sum_eq_single_of_mem v hv]
  · simp [D]
  intro x _ hx
  simp [hx]

#print axioms tails

end
end RailBridge.SixBlock
