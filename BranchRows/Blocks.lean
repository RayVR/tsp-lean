import FramePaint
import FrameAverage
import CableStar
import PriceSplice

/-!
# Six vertices at each cubic vertex

Each vertex of a complete bipartite block has one external edge.
The three pairs of sockets can all cross the bipartition.
In the other case one pair crosses it. Each cable joins the
two sockets at one end to the two at the other end in either order.
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

abbrev Hub := Bool × Fin 3
abbrev Cell := Fin 3 × Fin 3
abbrev BlockEdge (B E : Type) := (B × Cell) ⊕ (E × Bool)

/-- Interchange two sockets for the second type of block. -/
def sockets (t : Bool) : Hub ≃ Fin 3 × Bool :=
  (if t then Equiv.swap (false, (2 : Fin 3)) (true, 1) else Equiv.refl Hub).trans
    (Equiv.prodComm Bool (Fin 3))

def cellAt (v : Hub) (i : Fin 3) : Cell :=
  if v.1 then (i, v.2) else (v.2, i)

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

structure Ink where
  bit : Menu → Cell → Bool
  fix : Menu → Cell → Bool
  leadFix : Menu → Hub → Bool

def stub (t : Bool) (m : Menu) (v : Hub) : Bool :=
  socketBit m (sockets t v).1 (sockets t v).2

def Ink.starBits (R : Ink) (t : Bool) (m : Menu) (v : Hub) : Fin 4 → Bool :=
  Fin.cases (stub t m v) (fun j => R.bit m (cellAt v j))

/-- Both colors connect the block without external edges. -/
def Across (R : Ink) : Prop :=
  ∀ m c (f : Hub → Bool),
    (∀ a, R.bit m a = c ∨ R.fix m a = true → f (corners a).1 = f (corners a).2) →
    ∀ v w, f v = f w

/-- The exterior has one label after contraction. -/
def ToExterior (R : Ink) (t : Bool) (r : Hub) : Prop :=
  ∀ m c (f : Hub → Bool) (out : Bool),
    (∀ a, (corners a).1 ≠ r → (corners a).2 ≠ r →
      R.bit m a = c ∨ R.fix m a = true → f (corners a).1 = f (corners a).2) →
    (∀ v, v ≠ r → stub t m v = c ∨ R.leadFix m v = true → f v = out) →
    ∀ v, v ≠ r → f v = out

end
end RailBridge.Branch

/-!
# The two ends and the colors of each link
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

variable {B E : Type} {d : B × Fin 3 ≃ E × Bool} {t : B → Bool} {z : E → Bool}

theorem linkAt_tip (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool)
    (e : E) (h j : Bool) :
    linkAt d t z (tipAt d t z e h j).1 (tipAt d t z e h j).2 = (e,j) := by
  simp [linkAt, tipAt]

theorem tipAt_link (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool)
    (b : B) (v : Hub) :
    tipAt d t z (linkAt d t z b v).1 (d (b,(sockets (t b) v).1)).2
      (linkAt d t z b v).2 = (b,v) := by
  simp [linkAt, tipAt]

theorem linkAt_injective (hd : Distinct d) (t : B → Bool) (z : E → Bool) (b : B) :
    Function.Injective (linkAt d t z b) := by
  intro v u h
  have hj : (sockets (t b) v).1 = (sockets (t b) u).1 := hd b (Prod.mk.inj h).1
  have hh := tipAt_link d t z b v
  rw [h,hj,tipAt_link] at hh
  exact (Prod.mk.inj hh).2.symm

end
end RailBridge.Branch

/-!
# Colors and repairs on a network of blocks
-/

namespace RailBridge.Branch
open Finset Paired
noncomputable section

variable {B E : Type} {d : B × Fin 3 ≃ E × Bool} {t : B → Bool} {z : E → Bool}
variable [Fintype E] [DecidableEq E] {k : ℕ}

def colored (F : Frame d none k) (z : E → Bool) (R : B → Ink)
    (x : Draw E k) : BlockEdge B E → Bool
  | .inl a => paint F z (fun b => (R b).bit) x a
  | .inr (e,j) => sideBit F z x e (false,j)

theorem colored_link (F : Frame d none k) (t : B → Bool) (z : E → Bool)
    (R : B → Ink) (x : Draw E k) (b : B) (v : Hub) :
    colored F z R x (.inr (linkAt d t z b v)) =
      (stub (t b) (pick F (bias F z) b x) v ^^ F.sign x.1 b) := by
  let s := sockets (t b) v
  let p := d (b,s.1)
  have hp : d.symm p = (b,s.1) := d.symm_apply_apply _
  have ha := paint_arm (arm := fun j v => (j,v)) F z
    (y := fun _ m v => socketBit m v.1 v.2) (fun _ _ _ _ => rfl) x p.1 (p.2,s.2)
  simp only [paint,lead,Prod.mk.eta,hp] at ha
  change sideBit F z x p.1 (false,s.2 ^^ (p.2 && z p.1)) = _
  refine Eq.trans ?_ ha.symm
  simp only [sideBit, reduceCtorEq, ↓reduceIte, Bool.false_and,
    Bool.xor_false, Prod.mk.eta, Bool.xor_assoc]
  split
  next he =>
    cases h : p.2
    · rw [← h]
    · simpa [cable, ← h] using (F.equal _ _ he).mpr (by simp)
  next => simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem colored_star (F : Frame d none k) (t : B → Bool) (z : E → Bool)
    (R : B → Ink) (x : Draw E k) (b : B) (v : Hub) :
    colored F z R x ∘ portsAt d t z b v =
      fun j => (R b).starBits (t b) (pick F (bias F z) b x) v j ^^ F.sign x.1 b := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact colored_link F t z R x b v
  · rfl

variable [Fintype B] [DecidableEq B]

/-- Only the block that contains the root can charge a link. -/
def repairs (F : Frame d none k) (t : B → Bool) (z : E → Bool) (R : B → Ink)
    (r : B) (x : Draw E k) : Finset (BlockEdge B E) :=
  (univ.filter fun a : B × Cell => (R a.1).fix (pick F (bias F z) a.1 x) a.2).image
    Sum.inl ∪
  (univ.filter fun v => (R r).leadFix (pick F (bias F z) r x) v).image
    (fun v => Sum.inr (linkAt d t z r v))

end
end RailBridge.Branch
