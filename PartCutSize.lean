import PartEdges
import ShoreCuts

/-!
# The cut of a union of parts

An edge in one part gives no contribution.
The internal edges between parts and the four root edges give the complete cut size.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

theorem rim_not_between {x : E} (h : x ∈ rim g S) : x ∉ between g P := by
  intro h'
  obtain ⟨⟨h₁,h₂⟩,_⟩ := (mem_between _).mp h'
  exact (mem_rim _).mp h (iff_of_true h₁ h₂)

theorem part_cut_size (r : Fin 4 ≃ ↥(rim g S)) (P : Finpartition S)
    (f : P.parts → Bool) :
    outlet (blockEdge g P) (cell P ∘ near g S ∘ r) f =
      (rim g ((selected P f).biUnion id)).card := by
  let t := (selected P f).biUnion id
  let c (v : V) := decide (v ∈ t)
  have hin (v : S) : c v.val = f (cell P v) := by
    rw [Bool.eq_iff_iff]
    simp only [c,t,decide_eq_true_eq,selected_union_mem]
  have hout (v : V) (h : v ∉ S) : c v = false :=
    decide_eq_false fun ht => h (selected_union_sub P f ht)
  let l : ↥(between g P) ⊕ Fin 4 → E := Sum.elim Subtype.val (fun j => (r j).val)
  have hl : Function.Injective l := by
    rintro (x|i) (y|j) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · have h : x.val = (r j).val := he
      exact (rim_not_between (P := P) (r j).property (h ▸ x.property)).elim
    · have h : y.val = (r i).val := he.symm
      exact (rim_not_between (P := P) (r i).property (h ▸ y.property)).elim
    · exact congrArg Sum.inr (r.injective (Subtype.ext he))
  let cost : ↥(between g P) ⊕ Fin 4 → ℕ := Sum.elim
    (fun b => if f (blockEdge g P b).1 ≠ f (blockEdge g P b).2 then 1 else 0)
    (fun j => (f (cell P (near g S (r j)))).toNat)
  rw [rim_card,show outlet (blockEdge g P) (cell P ∘ near g S ∘ r) f = ∑ x, cost x by
    rw [Fintype.sum_sum_type]; rfl]
  apply Fintype.sum_of_injective l hl cost (fun e => jump (c (g e).1) (c (g e).2))
  · intro e he
    have hn : e ∉ rim g S := by
      intro h
      obtain ⟨j,hj⟩ := r.surjective ⟨e,h⟩
      exact he ⟨.inr j,congrArg Subtype.val hj⟩
    have hiff : (g e).1 ∈ S ↔ (g e).2 ∈ S := not_not.mp (fun h => hn ((mem_rim _).mpr h))
    by_cases h₁ : (g e).1 ∈ S
    · have h₂ := hiff.mp h₁
      have hparts : cell P ⟨(g e).1,h₁⟩ = cell P ⟨(g e).2,h₂⟩ := by
        apply Subtype.ext
        by_contra h
        exact he ⟨.inl ⟨e,(mem_between _).mpr ⟨⟨h₁,h₂⟩,h⟩⟩,rfl⟩
      rw [show c (g e).1 = c (g e).2 from (hin ⟨_,h₁⟩).trans
        ((congrArg f hparts).trans (hin ⟨_,h₂⟩).symm)]
      simp [jump]
    · simp [hout _ h₁,hout _ (mt hiff.mpr h₁),jump]
  · rintro (b|j)
    · let x := core g S (assembly g P (.inr b))
      change (if f (cell P x.1) ≠ f (cell P x.2) then 1 else 0) = jump (c x.1) (c x.2)
      rw [hin,hin]
      simp [jump]
    · change (f (cell P (near g S (r j)))).toNat =
        jump (c (g (r j)).1) (c (g (r j)).2)
      rw [← hin]
      have h := (mem_rim _).mp (r j).property
      by_cases h₁ : (g (r j)).1 ∈ S
      · have h₂ : (g (r j)).2 ∉ S := fun h₂ => h (iff_of_true h₁ h₂)
        rw [near_left _ h₁,hout _ h₂]
        cases c (g (r j)).1 <;> rfl
      have h₂ : (g (r j)).2 ∈ S := by tauto
      rw [near_right _ h₂,hout _ h₁]
      cases c (g (r j)).2 <;> rfl

#print axioms part_cut_size

end
end CutParityLaw
