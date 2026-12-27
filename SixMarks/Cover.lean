import SixMarks.Minors
import SixMarks.Pairings

/-!
# One arrangement for all three omissions

Use one bit for each list of twenty-four coefficients.
Check eight blocks to limit the memory of the kernel.
Choose the parts first. Each admissible pairing then gives
three tests. Each test can free one end of its omitted pair.
-/

namespace RailBridge.SixMarks
open Finset

open FiveMarks

abbrev Code := Fin 24 → Bool

/-- Remove one observed difference. In the coordinate with one
observation left, use only the coefficients of that observation. -/
def pick : Fin 6 → Fin 16 → Fin 24 :=
  ![![12,13,14,15,10,11,20,21,22,23,18,19,1,3,5,7],
    ![12,13,14,15,8,9,20,21,22,23,16,17,0,2,4,6],
    ![4,5,6,7,2,3,16,17,18,19,22,23,9,11,13,15],
    ![4,5,6,7,0,1,16,17,18,19,20,21,8,10,12,14],
    ![0,1,2,3,6,7,8,9,10,11,14,15,17,19,21,23],
    ![0,1,2,3,4,5,8,9,10,11,12,13,16,18,20,22]]

private def col (b : Fin 8) (i : Fin 24) :=
  if i.val < 21 then column 21 i.val
  else if b.val.testBit (i.val - 21) then full 21 else 0

/- Explicit indices share the expressions for the six deletions
and the fifteen pairings during kernel reduction. -/
private def table {α : Type} (f : Fin 6 → α) := ![f 0,f 1,f 2,f 3,f 4,f 5]

private def table15 {α : Type} (f : Fin 15 → α) :=
  ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14]

private theorem table_eq {α : Type} (f : Fin 6 → α) : table f = f := by
  funext i
  fin_cases i <;> rfl

private theorem table15_eq {α : Type} (f : Fin 15 → α) : table15 f = f := by
  funext i
  fin_cases i <;> rfl

private def enough (b : Fin 8) :=
  table fun d => table15 fun p => test (full 21) (fun i => col b (pick d i)) p

private def good (b : Fin 8) :=
  table15 fun t => allBits 21 (List.finRange 3) fun r =>
    anyBit (options t r) fun x => enough b x.1 x.2

private def succeeds (b : Fin 8) (s : Fin 25) :=
  allBits 21 (tests s) (good b)

private theorem coverage (b : Fin 8) : anyBit (List.finRange 25) (succeeds b) = full 21 := by
  fin_cases b <;> decide +kernel

private theorem code_index (z : Code) :
    ∃ b j, j < 2^21 ∧ ∀ i, (col b i).testBit j = z i := by
  obtain ⟨j,hj,hz⟩ := index_bits (n := 21) (fun i => z ⟨i.val,by omega⟩)
  have ht : ∀ x : Fin 3 → Bool, ∃ b : Fin 8, ∀ i, b.val.testBit i.val = x i := by
    decide +kernel
  obtain ⟨b,hb⟩ := ht (fun i => z ⟨i.val+21,by omega⟩)
  refine ⟨b,j,hj,fun i => ?_⟩
  unfold col
  split
  · exact hz ⟨i.val,by omega⟩
  have h : b.val.testBit (i.val - 21) = z i :=
    (hb ⟨i.val-21,by omega⟩).trans (congrArg z (Fin.ext (by dsimp; omega)))
  rw [h]
  cases z i <;> simp [full_on hj]

theorem arrange (z : Code) :
    ∃ s, ∀ t ∈ tests s, ∀ r, ∃ d p, (d,p) ∈ options t r ∧
      ∃ T, basis T ∧ detects (z ∘ pick d) (word p) T := by
  obtain ⟨b,j,hj,hz⟩ := code_index z
  have hf := full_on hj
  have h := hf
  rw [← coverage b] at h
  obtain ⟨s,_,hr⟩ := (anyBit_iff _ _ j).mp h
  refine ⟨s,fun t ht r => ?_⟩
  have ht' := (allBits_iff _ _ hj).mp hr t ht
  simp only [good,table15_eq] at ht'
  have hr' := (allBits_iff _ _ hj).mp ht' r (by simp)
  obtain ⟨⟨d,p⟩,hp,h⟩ := (anyBit_iff _ _ j).mp hr'
  simp only [enough,table_eq,table15_eq] at h
  exact ⟨d,p,hp,test_sound (z ∘ pick d) (y := col b ∘ pick d)
    hf (fun i => hz _) h⟩

#print axioms arrange

end RailBridge.SixMarks
