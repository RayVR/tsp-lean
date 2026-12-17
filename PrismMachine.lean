import Mathlib.Computability.TuringMachine
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
A fixed machine emits two cities for each column of a prism.
The first stack holds the unary column count, a zero and the matrix bits.
The other stacks hold the unary column index during the two output passes.
-/

namespace PrismMachine
open Turing TM2 TM2.Stmt Function

abbrev Config := Cfg (fun _ : Fin 3 => Bool) (Fin 5) (Bool × Bool)

/-- Five instructions count columns, consume the matrix and emit alternating pairs. -/
def program : Fin 5 → Stmt (fun _ : Fin 3 => Bool) (Fin 5) (Bool × Bool)
  | 0 => pop 0 (fun v x => (v.1, x.getD false))
      (branch Prod.snd
        (push 1 (fun _ => true) (load (fun v => (!v.1, false)) (goto fun _ => 0)))
        (goto fun _ => 1))
  | 1 => pop 0 (fun v x => (v.1, x.isSome))
      (goto fun v => if v.2 then 1 else 2)
  | 2 => pop 1 (fun v x => (v.1, x.isSome))
      (branch Prod.snd
        (push 0 Prod.fst (push 0 (fun _ => false) (goto fun _ => 3))) halt)
  | 3 => pop 1 (fun v x => (v.1, x.isSome))
      (branch Prod.snd
        (push 0 (fun _ => true) (push 2 (fun _ => true) (goto fun _ => 3)))
        (push 0 (fun v => !v.1) (push 0 (fun _ => false) (goto fun _ => 4))))
  | 4 => pop 2 (fun v x => (v.1, x.isSome))
      (branch Prod.snd
        (push 0 (fun _ => true) (push 1 (fun _ => true) (goto fun _ => 4)))
        (load (fun v => (!v.1, false)) (goto fun _ => 2)))

/-- The iteration is undefined one step after the machine halts. -/
def tick (s : Option Config) : Option Config := s.bind (TM2.step program)

def unary (n : ℕ) := List.replicate n true

private def state (i : Fin 5) (b f : Bool) (o : List Bool) (m n : ℕ) : Option Config :=
  some ⟨some i, (b,f), ![o, unary m, unary n]⟩

def terminal (o : List Bool) : Config := ⟨none,(false,false),![o,[],[]]⟩

private theorem upd0 (x y z u : List Bool) :
    update ![x,y,z] (0 : Fin 3) u = ![u,y,z] := by
  funext i
  fin_cases i <;> rfl

private theorem upd1 (x y z u : List Bool) :
    update ![x,y,z] (1 : Fin 3) u = ![x,u,z] := by
  funext i
  fin_cases i <;> rfl

private theorem upd2 (x y z u : List Bool) :
    update ![x,y,z] (2 : Fin 3) u = ![x,y,u] := by
  funext i
  fin_cases i <;> rfl

private theorem next_count (b f : Bool) (o : List Bool) (m : ℕ) :
    tick (state 0 b f (true :: o) m 0) = state 0 (!b) false o (m+1) 0 := by
  simp [tick,state,program,upd0,upd1,upd2,unary,List.replicate_succ]

private theorem next_first (b f : Bool) (o : List Bool) (m n : ℕ) :
    tick (state 3 b f o (m+1) n) = state 3 b true (true :: o) m (n+1) := by
  simp [tick,state,program,upd0,upd1,upd2,unary,List.replicate_succ]

private theorem next_second (b f : Bool) (o : List Bool) (m n : ℕ) :
    tick (state 4 b f o m (n+1)) = state 4 b true (true :: o) (m+1) n := by
  simp [tick,state,program,upd0,upd1,upd2,unary,List.replicate_succ]

def parity : ℕ → Bool
  | 0 => false
  | n+1 => !(parity n)

def word (i : ℕ) (b : Bool) : List Bool := unary i ++ [false,b]

def answer : ℕ → List Bool
  | 0 => []
  | n+1 => answer n ++ word n (parity n) ++ word n (!(parity n))

private theorem unary_succ (m : ℕ) : unary (m+1) = true :: unary m :=
  List.replicate_succ

private theorem unary_right (m : ℕ) (o : List Bool) :
    unary m ++ true :: o = unary (m+1) ++ o := by
  unfold unary
  rw [List.replicate_add]
  simp

private theorem count (payload : List Bool) (p m : ℕ) :
    tick^[p+1] (state 0 (parity m) false (unary p ++ false :: payload) m 0) =
      state 1 (parity (m+p)) false payload (m+p) 0 := by
  induction p generalizing m with
  | zero => simp [tick,state,program,upd0,unary]
  | succ p ih =>
    rw [iterate_succ_apply,unary_succ,List.cons_append,next_count,
      ← show parity (m+1) = !parity m from rfl,ih]
    rw [show m+1+p = m+(p+1) by omega]

private theorem consume (payload : List Bool) (p : ℕ) (f : Bool) :
    tick^[payload.length+1] (state 1 (parity p) f payload p 0) =
      state 2 (parity p) false [] p 0 := by
  induction payload generalizing f with
  | nil => simp [tick,state,program,upd0]
  | cons u l ih =>
    rw [List.length_cons,iterate_succ_apply]
    have h : tick (state 1 (parity p) f (u :: l) p 0) =
        state 1 (parity p) true l p 0 := by simp [tick,state,program,upd0]
    rw [h,ih]

private theorem first_copy (m n : ℕ) (b f : Bool) (o : List Bool) :
    tick^[m+1] (state 3 b f o m n) =
      state 4 b false (false :: (!b) :: (unary m ++ o)) 0 (n+m) := by
  induction m generalizing n f o with
  | zero => simp [tick,state,program,upd0,upd1,unary]
  | succ m ih =>
    rw [iterate_succ_apply,next_first,ih,unary_right]
    rw [show n+1+m = n+(m+1) by omega]

private theorem second_copy (m n : ℕ) (b f : Bool) (o : List Bool) :
    tick^[n+1] (state 4 b f o m n) =
      state 2 (!b) false (unary n ++ o) (m+n) 0 := by
  induction n generalizing m f o with
  | zero => simp [tick,state,program,upd2,unary]
  | succ n ih =>
    rw [iterate_succ_apply,next_second,ih,unary_right]
    rw [show m+1+n = m+(n+1) by omega]

private theorem output (p : ℕ) (o : List Bool) :
    tick^[p^2+2*p+1] (state 2 (parity p) false o p 0) =
      some (terminal (answer p ++ o)) := by
  induction p generalizing o with
  | zero => simp [tick,state,program,upd1,terminal,unary,answer,parity]
  | succ p ih =>
    have h : tick (state 2 (parity (p+1)) false o (p+1) 0) =
        state 3 (parity (p+1)) true (false :: parity (p+1) :: o) p 0 := by
      simp [tick,state,program,upd0,upd1,unary,List.replicate_succ]
    rw [show (p+1)^2+2*(p+1)+1 = (p^2+2*p+1)+(p+1)+(p+1)+1 by ring,
        iterate_succ_apply,h,iterate_add_apply,first_copy,Nat.zero_add,
        iterate_add_apply,second_copy,Nat.zero_add,parity,Bool.not_not,ih]
    simp [answer,word]

/-- The machine reads the full table. Its output depends only on the number of columns. -/
theorem run (p : ℕ) (payload : List Bool) :
    tick^[p^2 + 3*p + payload.length + 3]
      (some (TM2.init 0 (unary p ++ false :: payload))) =
        some (terminal (answer p)) := by
  have init_eq : some (TM2.init 0 (unary p ++ false :: payload)) =
      state 0 (parity 0) false (unary p ++ false :: payload) 0 0 := by
    unfold TM2.init state
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [init_eq,show p^2 + 3*p + payload.length + 3 =
      (p^2+2*p+1)+(payload.length+1)+(p+1) by ring,
    iterate_add_apply,count,Nat.zero_add,iterate_add_apply,consume,output,List.append_nil]

#print axioms run
end PrismMachine
