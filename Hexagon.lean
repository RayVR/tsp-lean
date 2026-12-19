import OpenShore
import Mathlib.Data.ZMod.Basic

/-!
# Six cities for each vertex of a cubic graph

A slot is one heavy edge. A unit edge joins each slot to the next slot.
Each edge of the cubic graph gives two light edges between its slots.
The two orientations of each slot allow the two choices of light edges.
-/

namespace Hexagon

open Finset

abbrev Slot := Fin 3
abbrev Corner := Slot × Bool
abbrev City (V : Type) := V × Corner

structure Wiring (V E : Type) where
  port : (E × Bool) ≃ (V × Slot)
  flip : V × Slot → Bool
  distinct : ∀ e, (port (e,false)).1 ≠ (port (e,true)).1

variable {V E : Type} (w : Wiring V E)

def Wiring.ends (e : E) : V × V :=
  ((w.port (e,false)).1, (w.port (e,true)).1)

def Wiring.edge (v : V) (i : Slot) : E := (w.port.symm (v,i)).1

def Wiring.tip (e : E) (s b : Bool) : City V :=
  let p := w.port (e,s)
  (p.1,p.2, b ^^ w.flip p)

def Wiring.view (v : V) (r : E → Bool) (i : Slot) : Bool :=
  r (w.edge v i) ^^ w.flip (v,i)

/-- A connected even multigraph in which each doubled edge is a bridge. -/
structure Walk (m : E → ℕ) : Prop where
  bound : ∀ e, m e ≤ 2
  connected : ∀ g : V → Bool, (∀ e, 0 < m e → g (w.ends e).1 = g (w.ends e).2) →
    ∀ v u, g v = g u
  even : ∀ v, Even (∑ i, m (w.edge v i))
  bridge : ∀ e, m e = 2 → ∃ g : V → Bool, g (w.ends e).1 ≠ g (w.ends e).2 ∧
    ∀ f, f ≠ e → 0 < m f → g (w.ends f).1 = g (w.ends f).2

/-- If there are two single edges, their slots are consecutive in one order. -/
def pair (d : Slot → ℕ) : Option Slot :=
  if d 0 = 1 ∧ d 1 = 1 then some 0
  else if d 1 = 1 ∧ d 2 = 1 then some 1
  else if d 2 = 1 ∧ d 0 = 1 then some 2
  else none

/-- The correction can omit a slot of multiplicity zero when there are no single edges. -/
def Legal (d : Slot → ℕ) (q : Option Slot) : Prop :=
  ∀ i, q = some i → pair d = none ∧ d i = 0

/-- Multiplicity of the unit edge from slot i to slot i+1. -/
def unitCount (p q : Option Slot) (r : Slot → Bool) (i : Slot) : ℕ :=
  match p with
  | none => if q = none then 1 else 2
  | some s =>
    let a := r s
    let b := !(r (s+1))
    if a && b then (if i = s then 0 else 1)
    else if !a && !b then (if i = s then 1 else 2)
    else if i = s then 2 else 1

/-- Heavy edges before the insertion of bridges. -/
def baseCount (p q : Option Slot) (r : Slot → Bool) (i : Slot) : ℕ :=
  match p with
  | none => if q = none then 1 else if q = some i then 0 else 2
  | some s =>
    let a := r s
    let b := !(r (s+1))
    if a && b then 1
    else if !a && !b then (if i = s+2 then 0 else 1)
    else if i = s then a.toNat else if i = s+1 then b.toNat else 1

def toggle (a : ℕ) : ℕ := if a = 0 then 1 else a - 1

def heavyCount (d : Slot → ℕ) (q : Option Slot) (r : Slot → Bool) (i : Slot) : ℕ :=
  let a := baseCount (pair d) q r i
  if d i = 2 then toggle a else a

def lightCount (n : ℕ) (t b : Bool) : ℕ :=
  if n = 2 then 1 else if n = 1 ∧ b = t then 1 else 0

end Hexagon
