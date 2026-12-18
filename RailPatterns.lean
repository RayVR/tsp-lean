import JoinCuts

/-!
# Two rails and four contacts

The first coordinate of a corner is the rail. The second is the end.
The first six patterns are pairs. The last pattern uses all four contacts.
The Boolean choice gives two alternatives for each exterior state.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

def arity (t : Fin 7) : ℕ := if t = 6 then 4 else 2

/-- Rows 0 and 1 use one rail. Rows 2 and 3 use one end.
Rows 4 and 5 use opposite corners. -/
def corner (t : Fin 7) (i : Fin (arity t)) : Bool × Bool :=
  let a := (false,false)
  let b := (false,true)
  let c := (true,false)
  let d := (true,true)
  let table : Fin 7 → Fin 4 → Bool × Bool :=
    ![![a,b,a,b], ![c,d,c,d], ![a,c,a,c], ![b,d,b,d], ![a,d,a,d], ![b,c,b,c], ![a,b,c,d]]
  table t ⟨i.val, lt_of_lt_of_le i.isLt (by unfold arity; split <;> omega)⟩

def split (t : Fin 7) (i : Fin (arity t)) : ZMod 2 :=
  if (corner t i).1 then 1 else 0

/-- Each rail has one or two copies. -/
def rail (t : Fin 7) (u r : Bool) : ℕ :=
  ![if r then 2 else 1, if r then 1 else 2, 1, 1,
    if r = u then 2 else 1, if r = u then 1 else 2, 1] t

/-- The last pattern uses a double rung if the exterior separates the rails. -/
def rung (t : Fin 7) (bad u b : Bool) : ℕ :=
  let m := if b = u then 1 else 0
  ![2*m, 2*m, if b then 1 else 0, if b then 0 else 1, m, m,
    if bad then 2*m else 0] t

theorem rail_pos : ∀ t u r, 0 < rail t u r := by decide

theorem rung_pos : ∀ t bad u, t ≠ 6 ∨ bad = true → ∃ b, 0 < rung t bad u b := by
  decide

private def value (x y z w : ZMod 2) (p : Bool × Bool) : ZMod 2 :=
  if p.1 then (if p.2 then w else z) else (if p.2 then y else x)

private theorem corners (t : Fin 7) (bad u : Bool) (x y z w : ZMod 2) :
    (rail t u false : ZMod 2) * (x + y) + (rail t u true : ZMod 2) * (z + w) +
      ((rung t bad u false : ZMod 2) * (x + z) + (rung t bad u true : ZMod 2) * (y + w)) +
      ∑ i, value x y z w (corner t i) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  fin_cases t <;> cases bad <;> cases u <;>
    simp [arity, rail, rung, value, corner, Fin.sum_univ_succ, h2] <;>
    ring_nf <;> simp [h2]

theorem parity (t : Fin 7) (bad u : Bool) (f : Bool × Bool → ZMod 2) :
    (∑ r, (rail t u r : ZMod 2) * (f (r, false) + f (r, true))) +
      (∑ b, (rung t bad u b : ZMod 2) * (f (false, b) + f (true, b))) +
      (∑ i, f (corner t i)) = 0 := by
  have hf (p : Bool × Bool) :
      value (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) p = f p := by
    rcases p with ⟨_|_,_|_⟩ <;> rfl
  have he := corners t bad u (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))
  simp_rw [hf] at he
  simpa only [Fintype.sum_bool, add_comm] using he

#print axioms parity

end
end RailBridge.Join.TwoRails
