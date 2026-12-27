import Rungs.Switch

/-!
# Two possible rows at a base edge
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

abbrev Slot := Bool × Bool

def rung (x : V) : City V × City V := ((x,0),(x,1))

def rail (p : V × V) (s i : 𝔽) : City V × City V := ((p.1,i),(p.2,i + s))

def loop (x : V) : City V × City V := ((x,0),(x,0))

def bit (b : Bool) : 𝔽 := if b then 1 else 0

def single (p : V × V) (s : 𝔽) (b : Bool) : Slot → City V × City V
  | (false,false) => rail p s (bit b)
  | _ => loop p.1

/-- The first two slots hold both rails or both rungs.
The other slots give one extra rung, or zero or two at the exceptional pair. -/
def square (p : V × V) (s : 𝔽) (o z b : Bool) : Slot → City V × City V
  | (false,false) => if o then rung p.1 else rail p s 0
  | (false,true) => if o then rung p.2 else rail p s 1
  | (true,false) => if b then loop p.1 else rung p.1
  | (true,true) => if b = z then loop p.1 else rung p.2

omit [Fintype V] [DecidableEq V] in
theorem single_sum (p : V × V) (s : 𝔽) (b : Bool) (f : City V → 𝔽) :
    parity f (single p s b) = f (p.1,bit b) + f (p.2,bit b + s) := by
  simp [parity,Fintype.sum_prod_type,Fintype.sum_bool,single,rail,loop,twice]

theorem both {A : Type} [AddCommMonoid A] (s : 𝔽) (q : 𝔽 → A) : q s + q (1+s) = q 0 + q 1 := by
  rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) s with h|h <;>
    rw [h] <;> simp [twice,add_comm]

omit [Fintype V] [DecidableEq V] in
theorem square_sum (p : V × V) (s : 𝔽) (o z b : Bool) (f : City V → 𝔽) :
    parity f (square p s o z b) =
      ((if b = z then 0 else diff f p.2) + if b then 0 else diff f p.1) +
      (diff f p.1 + diff f p.2) := by
  rw [parity,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  congr 1
  · cases b <;> cases z <;> simp [square,rung,loop,twice,diff]
  cases o
  · simp only [square,Bool.false_eq_true,if_false,rail,zero_add,diff]
    have h := both s (fun j => f (p.2,j))
    rw [← h]
    abel
  simp [square,rung,diff,add_comm]

omit [Fintype V] [DecidableEq V] in
theorem single_switch (p : V × V) (s : 𝔽) (b : Bool) (f : City V → 𝔽) :
    parity f (single p s (!b)) = parity f (single p s b) + (diff f p.1 + diff f p.2) := by
  have h : parity f (single p s false) + parity f (single p s true) =
      diff f p.1 + diff f p.2 := by
    simp [single_sum,bit,diff]
    rw [← both s (fun j => f (p.2,j))]
    abel
  rw [← h]
  cases b
  · rw [← add_assoc,twice,zero_add]
    rfl
  rw [add_left_comm,twice,add_zero]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem square_switch (p : V × V) (s : 𝔽) (o z b : Bool) (f : City V → 𝔽) :
    parity f (square p s o z (!b)) =
      parity f (square p s o z b) + (diff f p.1 + diff f p.2) := by
  rw [square_sum,square_sum]
  generalize diff f p.1 = x
  generalize diff f p.2 = y
  revert b z x y
  decide

#print axioms single_switch
#print axioms square_switch

end
end RailBridge.Rungs
