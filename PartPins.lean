import PartEnds
import PinIncidence

/-!
# The incidences of a partition

The four root ends and the two ends of each internal edge use each child port one time.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

variable (r : Fin 4 ≃ ↥(rim g S)) (d : ∀ i : P.parts, Fin 4 ≃ ↥(rim g i))

theorem part_pins :
    Function.Bijective (pinList (parentEnd r d) (partLink d)) := by
  have hid (x) : original d (pinList (parentEnd r d) (partLink d) x) =
      Sum.elim (fun j => (r j).val) (fun b : ↥(between g P) × Bool => b.1.val) x := by
    rcases x with j|⟨b,_|_⟩ <;> exact original_socket d _ _ _
  constructor
  · intro x y he
    have hh := (hid x).symm.trans ((congrArg (original d) he).trans (hid y))
    rcases x with i|⟨b,v⟩ <;> rcases y with j|⟨c,w⟩
    · exact congrArg Sum.inl (r.injective (Subtype.ext hh))
    · change (r i).val = c.val at hh
      exact (rim_not_between (P := P) (r i).property (hh.symm ▸ c.property)).elim
    · change b.val = (r j).val at hh
      exact (rim_not_between (P := P) (r j).property (hh ▸ b.property)).elim
    have heq : b = c := Subtype.ext hh
    subst c
    cases v <;> cases w
    · rfl
    · exact (block_loopless b (congrArg Prod.fst he)).elim
    · exact (block_loopless b (congrArg Prod.fst he.symm)).elim
    · rfl
  · rintro ⟨i,j⟩
    let x := d i j
    rcases part_external i x with h|h
    · let a : ↥(rim g S) := ⟨x,h⟩
      obtain ⟨l,hl⟩ := r.surjective a
      refine ⟨.inl l,original_inj d _ _ ?_ ?_⟩
      · change cell P (near g S (r l)) = i
        rw [hl]
        exact (rim_part P a i).mp x.property
      · rw [hid]
        exact congrArg Subtype.val hl
    let b : ↥(between g P) := ⟨x,h⟩
    rcases (between_part b i).mp x.property with hl|hr
    · exact ⟨.inr (b,false),original_inj d _ _ hl (hid _)⟩
    exact ⟨.inr (b,true),original_inj d _ _ hr (hid _)⟩

#print axioms part_pins

end
end CutParityLaw
