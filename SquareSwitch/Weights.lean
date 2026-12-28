import SquareSwitch.Event

/-!
# Different cut weights for the fixed and mixed factors

The fixed weight and the mixed allowance sum to six units per edge.
For an arbitrary switch, the allowance must cover twice the mixed weight.
A square requires this bound only for a pair against the entire square.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {k : ℕ} {u w : E → ℕ} {i : I} {P : Finset E}

def row (s : Switches g I) (A : Finset I) := color (s.mixed A) true

def allowance (k : ℕ) (u : E → ℕ) (e : E) := 6*k - u e

/-- A switch on which each edge pays for itself. -/
def Direct (s : Switches g I) (k : ℕ) (u w : E → ℕ) (i : I) :=
  ∀ e ∈ s.tile i, 2*w e ≤ allowance k u e

/-- The conditions on a single edge and a single switch. -/
structure Rates (s : Switches g I) (k : ℕ) (u w : E → ℕ) : Prop where
  pos : 0 < k
  fixed : ∀ e, u e ≤ 4*k
  mixed : ∀ e, w e ≤ 3*k
  share : ∀ e, w e ≤ allowance k u e
  local_bound : ∀ i, s.Direct k u w i ∨ (s.Square i ∧
    ∀ A, 2 * (∑ e ∈ s.active A i, w e) ≤ ∑ e ∈ s.tile i, allowance k u e)

variable [Fintype V]

/-- Each row tests only those cuts that it misses. -/
def WideRows (s : Switches g I) : Prop :=
  ∃ k u w, s.Rates k u w ∧ (∀ b, Wide g u (12*k) (color s.first b)) ∧
    ∀ A, Wide g w (12*k) (s.row A)

def feeSum (s : Switches g I) (P : Finset E) (a : E → ℕ) (i : I) :=
  ∑ e ∈ P ∩ s.tile i, a e

variable [Fintype I]

omit [Fintype V] in
theorem sum_feeSum (s : Switches g I) (P : Finset E) (a : E → ℕ) :
    ∑ i, s.feeSum P a i = ∑ e ∈ P, a e := by
  have h (i) : P ∩ s.tile i = P.filter fun e => s.idx e = i := by
    ext
    simp [tile]
  simp_rw [feeSum,h,sum_filter]
  rw [sum_comm]
  simp

open scoped Classical in
def paired (s : Switches g I) (k : ℕ) (u w : E → ℕ) (P : Finset E) :=
  univ.filter fun i => s.Direct k u w i ∨ s.tile i ⊆ P

omit [Fintype V] in
theorem mem_paired : i ∈ s.paired k u w P ↔ s.Direct k u w i ∨ s.tile i ⊆ P := by
  classical
  simp [paired]

omit [Fintype V] in
theorem Rates.partial_square (hr : s.Rates k u w) (hi : i ∉ s.paired k u w P) :
    s.Square i ∧ ¬ s.tile i ⊆ P := by
  rw [mem_paired,not_or] at hi
  exact ⟨((hr.local_bound i).resolve_left hi.1).1,hi.2⟩

end Switches

end
end RailBridge.SquareSwitch
