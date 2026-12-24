import FramePaint
import FrameAverage
import CableStar
import PriceSplice

/-!
# Six vertices at each base vertex
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

abbrev Hub := Bool × Fin 3
abbrev Cell := Fin 3 × Fin 3
abbrev BlockEdge (B E : Type) := (B × Cell) ⊕ (E × Bool)

/-- Interchange two sockets for the second paired layout. -/
def sockets (t : Bool) : Hub ≃ Fin 3 × Bool :=
  (if t then Equiv.swap (false, (2 : Fin 3)) (true, 1) else Equiv.refl Hub).trans
    (Equiv.prodComm Bool (Fin 3))

def cellAt (v : Hub) (i : Fin 3) : Cell :=
  if v.1 then (i, v.2) else (v.2, i)

theorem cellAt_injective (v : Hub) : Function.Injective (cellAt v) := by
  rcases v with ⟨c,k⟩
  intro i j h
  cases c
  · simpa [cellAt] using congrArg Prod.snd h
  · simpa [cellAt] using congrArg Prod.fst h

def corners (a : Cell) : Hub × Hub := ((false,a.1),(true,a.2))

variable {B E : Type}

def tipAt (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool)
    (e : E) (h j : Bool) : B × Hub :=
  let p := d.symm (e,h)
  (p.1,(sockets (t p.1)).symm (p.2,j ^^ (h && z e)))

def blocks (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool) :
    BlockEdge B E → (B × Hub) × (B × Hub)
  | .inl (b,a) => ((b,(corners a).1),(b,(corners a).2))
  | .inr (e,j) => (tipAt d t z e false j,tipAt d t z e true j)

/-- The unique outer edge at a block vertex. -/
def linkAt (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool)
    (b : B) (v : Hub) : E × Bool :=
  let a := sockets (t b) v
  let p := d (b,a.1)
  (p.1,a.2 ^^ (p.2 && z p.1))

/-- Position zero is the link. The three other positions are internal edges. -/
def portsAt (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool)
    (b : B) (v : Hub) : Fin 4 → BlockEdge B E :=
  Fin.cases (.inr (linkAt d t z b v)) (fun j => .inl (b,cellAt v j))

end
end RailBridge.Branch
