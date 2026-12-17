import Mathlib.Computability.TuringMachine
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
A fixed machine scans an integer matrix with entries in `{0,1,3,4}`.
The first bit of a row determines if the machine keeps that row.
For each selected row, the output gives the positions of zero and one.
The machine reverses the order of the two positions on each second selected row.
-/

namespace PrismScan
open Turing TM2 TM2.Stmt Function

structure Reg where
  turn : Bool
  keep : Bool
  same : Bool
  flag : Bool
  deriving Inhabited

abbrev Config := Cfg (fun _ : Fin 2 => Bool) (Fin 3) Reg
private abbrev Code := Stmt (fun _ : Fin 2 => Bool) (Fin 3) Reg

private def emit : Code :=
  pop 0 (fun s x => { s with flag := x.getD false })
    (branch Reg.keep
      (push 1 (fun s => s.flag && (s.same != s.turn))
        (push 1 (fun s => s.flag && (s.same == s.turn))
          (load (fun s => ⟨s.turn,true,false,false⟩) (goto fun _ => 1))))
      (load (fun s => ⟨s.turn,false,false,false⟩) (goto fun _ => 1)))

/-- The three labels process the first cell, the rest of a row and the last copy. -/
def program : Fin 3 → Code
  | 0 => pop 0 (fun s x => ⟨s.turn,x.getD false,x.getD false,x.isSome⟩)
      (branch Reg.flag emit (load (fun _ => default) (goto fun _ => 2)))
  | 1 => pop 0 (fun s x => { s with flag := x.getD false })
      (branch Reg.flag
        (pop 0 (fun s x => { s with same := x.getD false }) emit)
        (load (fun s => ⟨s.turn != s.keep,false,false,false⟩) (goto fun _ => 0)))
  | 2 => pop 1 (fun _ x => ⟨false,false,x.getD false,x.isSome⟩)
      (branch Reg.flag
        (push 0 Reg.same (load (fun _ => default) (goto fun _ => 2))) halt)

def tick (s : Option Config) : Option Config := s.bind (TM2.step program)

def terminal (o : List Bool) : Config := ⟨none,default,![o,[]]⟩

private def state (l : Fin 3) (t k : Bool) (i o : List Bool) : Option Config :=
  some ⟨some l,⟨t,k,false,false⟩,![i,o]⟩

def keep (x : ℕ) := decide (x = 0 ∨ x = 3)

def bits (x : ℕ) := [keep x,decide (x ≤ 1)]

def tailBits (xs : List ℕ) := xs.flatMap (fun x => true :: bits x) ++ [false]

def rowBits (x : ℕ) (xs : List ℕ) := bits x ++ tailBits xs

def pixel (t : Bool) (x : ℕ) :=
  if t then [decide (x = 1),decide (x = 0)] else [decide (x = 0),decide (x = 1)]

def marks (t k : Bool) (xs : List ℕ) :=
  if k then xs.flatMap (pixel t) else []

private theorem upd0 (x y u : List Bool) :
    update ![x,y] (0 : Fin 2) u = ![u,y] := by
  funext i
  fin_cases i <;> rfl

private theorem upd1 (x y u : List Bool) :
    update ![x,y] (1 : Fin 2) u = ![x,u] := by
  funext i
  fin_cases i <;> rfl

private theorem pixel_eq (t : Bool) (x : ℕ) :
    pixel t x =
      [decide (x ≤ 1) && (keep x != t), decide (x ≤ 1) && (keep x == t)] := by
  rcases x with _ | _ | x
  · cases t <;> rfl
  · cases t <;> rfl
  · cases t <;> simp [pixel,keep]

private theorem step_head (t : Bool) (x : ℕ) (i o : List Bool) :
    tick (state 0 t false (bits x ++ i) o) =
      state 1 t (keep x) i ((marks t (keep x) [x]).reverse ++ o) := by
  cases h : keep x <;> simp [tick,state,bits,program,emit,upd0,upd1,marks,pixel_eq,h]

private theorem step_cell (t k : Bool) (x : ℕ) (i o : List Bool) :
    tick (state 1 t k (true :: (bits x ++ i)) o) =
      state 1 t k i ((marks t k [x]).reverse ++ o) := by
  cases k <;> simp [tick,state,bits,program,emit,upd0,upd1,marks,pixel_eq]

private theorem step_end (t k : Bool) (i o : List Bool) :
    tick (state 1 t k (false :: i) o) = state 0 (t != k) false i o := by
  simp [tick,state,program,upd0]

private theorem marks_cons (t k : Bool) (x : ℕ) (xs : List ℕ) :
    marks t k (x :: xs) = marks t k [x] ++ marks t k xs := by
  cases k <;> simp [marks]

private theorem scan_tail (t k : Bool) (xs : List ℕ) (i o : List Bool) :
    tick^[xs.length+1] (state 1 t k (tailBits xs ++ i) o) =
      state 0 (t != k) false i ((marks t k xs).reverse ++ o) := by
  induction xs generalizing o with
  | nil => simpa [tailBits,marks] using step_end t k i o
  | cons x xs ih =>
    have h : tailBits (x :: xs) ++ i = true :: (bits x ++ (tailBits xs ++ i)) := by
      simp [tailBits]
    rw [h,List.length_cons,iterate_succ_apply,step_cell,ih,marks_cons t k x xs]
    simp

private theorem scan_row (t : Bool) (x : ℕ) (xs : List ℕ) (i o : List Bool) :
    tick^[xs.length+2] (state 0 t false (rowBits x xs ++ i) o) =
      state 0 (t != keep x) false i ((marks t (keep x) (x :: xs)).reverse ++ o) := by
  rw [rowBits,List.append_assoc,iterate_succ_apply,step_head,scan_tail,marks_cons t (keep x) x xs]
  simp

private theorem copy (xs ys : List Bool) :
    tick^[xs.length+1] (state 2 false false ys xs) =
      some (terminal (xs.reverse ++ ys)) := by
  induction xs generalizing ys with
  | nil => simp [tick,state,terminal,program,upd1]; rfl
  | cons b xs ih =>
    have h : tick (state 2 false false ys (b :: xs)) =
        state 2 false false (b :: ys) xs := by simp [tick,state,program,upd0,upd1]; rfl
    rw [List.length_cons,iterate_succ_apply,h,ih]
    simp

private theorem finish (t : Bool) (o : List Bool) :
    tick^[o.length+2] (state 0 t false [] o) = some (terminal o.reverse) := by
  have h : tick (state 0 t false [] o) = state 2 false false [] o := by
    simp [tick,state,program,upd0]
    rfl
  rw [iterate_succ_apply,h,copy,List.append_nil]

section Matrix

variable {n : ℕ} [NeZero n] (c : Fin n → Fin n → ℕ)

private def rest (i : Fin n) := ((List.finRange n).drop 1).map (c i)

def input (rows : List (Fin n)) : List Bool :=
  rows.flatMap fun i => rowBits (c i 0) (rest c i)

def screen : Bool → List (Fin n) → List Bool
  | _, [] => []
  | t, i :: rows =>
    let k := keep (c i 0)
    marks t k ((List.finRange n).map (c i)) ++ screen (t != k) rows

private theorem rest_eq (i : Fin n) :
    c i 0 :: rest c i = (List.finRange n).map (c i) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => simp [rest,List.finRange_succ]

private theorem length_rest (i : Fin n) :
    (rest c i).length + 1 = n := by
  simpa using congrArg List.length (rest_eq c i)

theorem input_length : (input c (List.finRange n)).length = 3*n^2 := by
  have hr (i : Fin n) : (rowBits (c i 0) (rest c i)).length = 3*n := by
    simp only [rowBits,tailBits,List.length_append,List.length_flatMap,bits,
      List.length_cons,List.length_nil,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    have h := length_rest c i
    omega
  simp only [input,List.length_flatMap,hr,List.map_const',List.sum_replicate,
    nsmul_eq_mul,Nat.cast_id,List.length_finRange]
  ring

private theorem rows_run (t : Bool) (rows : List (Fin n)) (o : List Bool) :
    ∃ b : Bool, tick^[rows.length*(n+1)] (state 0 t false (input c rows) o) =
      state 0 b false [] ((screen c t rows).reverse ++ o) := by
  induction rows generalizing t o with
  | nil => exact ⟨t, by simp [input,screen]⟩
  | cons i rows ih =>
    let k := keep (c i 0)
    let z := (marks t k (c i 0 :: rest c i)).reverse ++ o
    obtain ⟨b,hb⟩ := ih (t != k) z
    refine ⟨b,?_⟩
    have h : (rows.length+1)*(n+1) = rows.length*(n+1) + ((rest c i).length+2) := by
      rw [Nat.succ_mul]
      have hr := length_rest c i
      omega
    have hin : input c (i :: rows) = rowBits (c i 0) (rest c i) ++ input c rows := rfl
    rw [List.length_cons,h,iterate_add_apply,hin,scan_row,hb]
    simp [screen,z,k,rest_eq]

/-- The exact step count includes the last copy and halt. -/
theorem run :
    let rows := List.finRange n
    let o := screen c false rows
    tick^[n*(n+1)+o.length+2] (some (TM2.init 0 (input c rows))) = some (terminal o) ∧
    tick (some (terminal o)) = none := by
  intro rows o
  have hin : some (TM2.init 0 (input c rows)) = state 0 false false (input c rows) [] := by
    unfold TM2.init state
    congr 2
    funext i
    fin_cases i <;> rfl
  obtain ⟨b,hb⟩ := rows_run c false (List.finRange n) []
  rw [List.length_finRange,List.append_nil] at hb
  refine ⟨?_,rfl⟩
  rw [hin,show n*(n+1)+o.length+2 = (o.reverse.length+2)+n*(n+1) by
    rw [List.length_reverse]; omega,iterate_add_apply]
  change tick^[o.reverse.length+2]
    (tick^[n*(n+1)] (state 0 false false (input c (List.finRange n)) [])) = _
  rw [hb,finish,List.reverse_reverse]

end Matrix

#print axioms run
#print axioms input_length

end PrismScan
