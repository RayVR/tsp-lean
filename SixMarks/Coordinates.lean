import SixMarks.Cover

/-!
# Remove one of the six observations

After the removal, put the color with one observation last.
The other two colors retain two observations each. The reduced
forms use sixteen of the original twenty-four coefficients.
-/

namespace RailBridge.SixMarks
open Finset

open FiveMarks

def start : Labels := ![0,0,1,1,2,2]

def expanded (z : Code) (x : Fin 6 → Bool) (i : Fin 6) : Vector :=
  let p (j k) := (z j && x 0) ^^ (z k && x 1)
  let q (j k) := (z j && x 2) ^^ (z k && x 3)
  let r (j k) := (z j && x 4) ^^ (z k && x 5)
  ![![x 0,x 1,p 0 1,p 2 3,p 4 5,p 6 7] i,
    ![q 8 9,q 10 11,x 2,x 3,q 12 13,q 14 15] i,
    ![r 16 17,r 18 19,r 20 21,r 22 23,x 4,x 5] i]

private def rot : Fin 6 → Fin 3 → Fin 3 :=
  ![![1,2,0],
    ![1,2,0],
    ![0,2,1],
    ![0,2,1],
    ![0,1,2],
    ![0,1,2]]

noncomputable def rotate (d : Fin 6) : Equiv.Perm (Fin 3) :=
  let h : Function.Injective (rot d) :=
    fun i j => (by decide +kernel : ∀ d i j, rot d i = rot d j → i = j) d i j
  Equiv.ofBijective (rot d) ⟨h,Finite.surjective_of_injective h⟩

theorem rotate_keep : ∀ d i, start (keep d i) = rotate d (initial i) := by
  decide +kernel

theorem shrink (z : Code) (x : Fin 6 → Bool) (d : Fin 6) (hd : x d = false)
    (i : Fin 5) (k : Fin 3) :
    expanded z x (keep d i) (rotate d k) =
      forms Bool.xor Bool.and (z ∘ pick d) (x ∘ keep d) i k := by
  change expanded z x (keep d i) (rot d k) = _
  fin_cases d <;> simp at hd <;> fin_cases i <;> fin_cases k <;>
    simp [expanded,rot,keep,forms,pick,hd]

#print axioms shrink

end RailBridge.SixMarks
