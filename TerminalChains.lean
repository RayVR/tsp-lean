import OddConditioning
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.BooleanAlgebra

/-!
An involution fixes three terminals and pairs all other vertices.
Each selected edge joins two components and uses one free endpoint from each.
A component with one free endpoint has a terminal. A component with two has none.
-/

namespace TerminalChains
open Finset OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A color that is constant on the fixed pairs and on the selected edges. -/
def Respects (τ : V → V) (S : Finset (V × V)) (f : V → Bool) : Prop :=
  (∀ x, f x = f (τ x)) ∧ (∀ e ∈ S, f e.1 = f e.2)

/-- Two vertices belong to the same component if no such color separates them. -/
def Linked (τ : V → V) (S : Finset (V × V)) (u v : V) : Prop :=
  ∀ f, Respects τ S f → f u = f v

noncomputable def part (τ : V → V) (S : Finset (V × V)) (u : V) : Finset V := by
  classical
  exact univ.filter (Linked τ S u)

noncomputable def parts (τ : V → V) (S : Finset (V × V)) : Finset (Finset V) :=
  univ.image (part τ S)

def tips (τ : V → V) (B : Finset V) := B.filter (fun x => τ x = x)

def free (S : Finset (V × V)) (B : Finset V) := B \ covered S

/-- Each chain keeps a free endpoint. This excludes cycles and paths between terminals. -/
def Valid (τ : V → V) (S : Finset (V × V)) : Prop :=
  IsMatching S ∧ ∀ u, (free S (part τ S u)).Nonempty

/-- The components with no terminal. -/
noncomputable def pairs (τ : V → V) (S : Finset (V × V)) :=
  (parts τ S).filter (fun B => tips τ B = ∅)

/-- The number of selected edges of an admissible component. -/
def len (B : Finset V) : ℕ := (B.card - 1) / 2

variable {τ : V → V} {S : Finset (V × V)} {u v : V}

omit [DecidableEq V] in
@[simp] theorem mem_part : v ∈ part τ S u ↔ Linked τ S u v := by
  classical
  simp [part]

omit [Fintype V] [DecidableEq V] in
theorem linked_equiv (τ : V → V) (S : Finset (V × V)) : Equivalence (Linked τ S) :=
  ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,fun h g f hf => (h f hf).trans (g f hf)⟩

omit [DecidableEq V] in
theorem self_mem (τ : V → V) (S : Finset (V × V)) (u : V) : u ∈ part τ S u :=
  mem_part.mpr ((linked_equiv τ S).refl u)

omit [DecidableEq V] in
theorem part_eq : part τ S u = part τ S v ↔ Linked τ S u v := by
  constructor
  · intro h
    exact mem_part.mp (h.symm ▸ self_mem τ S v : v ∈ part τ S u)
  intro h
  ext x
  simp only [mem_part]
  have E := linked_equiv τ S
  exact ⟨fun a => E.trans (E.symm h) a,fun a => E.trans h a⟩

theorem part_mem (τ : V → V) (S : Finset (V × V)) (u : V) : part τ S u ∈ parts τ S :=
  mem_image.mpr ⟨u,mem_univ _,rfl⟩

omit [DecidableEq V] in
theorem disjoint_of_ne (hne : part τ S u ≠ part τ S v) :
    Disjoint (part τ S u) (part τ S v) := by
  rw [disjoint_left]
  intro x hx hy
  exact hne ((part_eq.mpr (mem_part.mp hx)).trans (part_eq.mpr (mem_part.mp hy)).symm)

end TerminalChains
