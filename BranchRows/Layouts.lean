import BranchRows.Checks
import BranchRows.StarSix

/-!
# Menu layouts for block-row tables

The six ports have sixteen relative color patterns and three rows per pattern.
-/

namespace RailBridge.Branch.Generic
open Finset Paired
open scoped Classical
noncomputable section

private def fourCode : FourBits → ℕ
  | (a,b,c,d) => 8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat

private theorem fourCode_lt (m : FourBits) : fourCode m < 16 := by
  rcases m with ⟨a,b,c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [fourCode]

private theorem fourCode_injective : Function.Injective fourCode := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ heq
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;> fin_cases h <;>
    simp [fourCode] at heq ⊢

private def sixRow (m : FourBits × Fin 3) : Fin 48 :=
  ⟨3 * fourCode m.1 + m.2.val,by have := fourCode_lt m.1; omega⟩

private theorem sixRow_injective : Function.Injective sixRow := by
  intro m n h
  apply Prod.ext
  · apply fourCode_injective
    have hv := congrArg Fin.val h
    have hm := m.2.isLt
    have hn := n.2.isLt
    dsimp only [sixRow] at hv
    omega
  · apply Fin.ext
    have hv := congrArg Fin.val h
    have hm := m.2.isLt
    have hn := n.2.isLt
    dsimp only [sixRow] at hv
    omega

/-- Four relative bits and one replica index give the forty-eight-row layout. -/
def sixLayout : Layout (FourBits × Fin 3) where
  scale := 4
  scale_pos := by decide
  card_eq := by simp [FourBits]
  stub m := completedNibble m.1
  row := sixRow
  row_injective := sixRow_injective
  tally f := ∑ i, (f i).toNat
  tally_eq := fun _ => rfl

#print axioms sixLayout
end
end RailBridge.Branch.Generic
