import Mathlib.Computability.TuringMachine
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
A two-stack TM2 machine replaces each symbol `x` of an input list on `Fin 65536` with `f x`.
The `scan` label pops each symbol `x` from stack 0 and pushes `f x` to stack 1.
The `copy` label moves each symbol from stack 1 to stack 0 and stops the machine.
-/

namespace FiniteScan
open Turing TM2 TM2.Stmt Function

inductive Label where
  | scan
  | copy
  deriving Inhabited

abbrev Config := Cfg (fun _ : Fin 2 => Fin 65536) Label (Option (Fin 65536))
private abbrev Code := Stmt (fun _ : Fin 2 => Fin 65536) Label (Option (Fin 65536))

/-- The two labels write the new symbols to stack 1 and move them to stack 0. -/
def program (f : Fin 65536 → Fin 65536) : Label → Code
  | .scan => pop 0 (fun _ x => x)
      (branch Option.isSome
        (push 1 (fun s => f (s.getD 0)) (goto fun _ => .scan))
        (goto fun _ => .copy))
  | .copy => pop 1 (fun _ x => x)
      (branch Option.isSome
        (push 0 (fun s => s.getD 0) (goto fun _ => .copy))
        halt)

def tick (f : Fin 65536 → Fin 65536) (s : Option Config) : Option Config :=
  s.bind (TM2.step (program f))

def terminal (o : List (Fin 65536)) : Config := ⟨none, default, ![o, []]⟩

private def state (l : Label) (v : Option (Fin 65536)) (s0 s1 : List (Fin 65536)) : Option Config :=
  some ⟨some l, v, ![s0, s1]⟩

private theorem upd0 (x y u : List (Fin 65536)) :
    update ![x, y] (0 : Fin 2) u = ![u, y] := by
  funext i
  fin_cases i <;> rfl

private theorem upd1 (x y u : List (Fin 65536)) :
    update ![x, y] (1 : Fin 2) u = ![x, u] := by
  funext i
  fin_cases i <;> rfl

private theorem scan_pass (f : Fin 65536 → Fin 65536) (v : Option (Fin 65536))
    (xs ys : List (Fin 65536)) :
    (tick f)^[xs.length + 1] (state .scan v xs ys) =
      state .copy none [] ((xs.map f).reverse ++ ys) := by
  induction xs generalizing v ys with
  | nil => simp [tick, state, program, upd0]
  | cons x xs ih =>
    have h : tick f (state .scan v (x :: xs) ys) = state .scan (some x) xs (f x :: ys) := by
      simp [tick, state, program, upd0, upd1]
    rw [List.length_cons, iterate_succ_apply, h, ih]
    simp

private theorem copy_pass (f : Fin 65536 → Fin 65536) (v : Option (Fin 65536))
    (ys zs : List (Fin 65536)) :
    (tick f)^[ys.length + 1] (state .copy v zs ys) =
      some (terminal (ys.reverse ++ zs)) := by
  induction ys generalizing v zs with
  | nil =>
    simp [tick, state, terminal, program, upd1]
    rfl
  | cons y ys ih =>
    have h : tick f (state .copy v zs (y :: ys)) = state .copy (some y) (y :: zs) ys := by
      simp [tick, state, program, upd0, upd1]
    rw [List.length_cons, iterate_succ_apply, h, ih]
    simp

/-- The step count includes the scan pass, the copy pass and the halt step. -/
theorem run (f : Fin 65536 → Fin 65536) (xs : List (Fin 65536)) :
    (tick f)^[2 * xs.length + 2] (some (Turing.TM2.init 0 xs)) = some (terminal (xs.map f)) ∧
    tick f (some (terminal (xs.map f))) = none := by
  have hin : some (Turing.TM2.init 0 xs) = state .scan none xs [] := by
    unfold TM2.init state
    congr 2
    funext i
    fin_cases i <;> rfl
  refine ⟨?_, rfl⟩
  have hsteps : 2 * xs.length + 2 = ((xs.map f).reverse.length + 1) + (xs.length + 1) := by
    simp
    omega
  rw [hin, hsteps, iterate_add_apply, scan_pass, List.append_nil, copy_pass,
    List.reverse_reverse, List.append_nil]

#print axioms run

end FiniteScan
