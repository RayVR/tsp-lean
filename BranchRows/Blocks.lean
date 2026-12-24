import BranchRows.Checks

/-!
# Colors and repairs on a paired block network
-/

namespace RailBridge.Branch
open Finset Paired
open Generic
noncomputable section

variable {B E : Type} {d : B × Fin 3 ≃ E × Bool} {t : B → Bool} {z : E → Bool}

theorem linkAt_tip (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool)
    (e : E) (h j : Bool) :
    linkAt d t z (tipAt d t z e h j).1 (tipAt d t z e h j).2 = (e,j) := by
  simp [linkAt,tipAt]

theorem tipAt_link (d : B × Fin 3 ≃ E × Bool) (t : B → Bool) (z : E → Bool)
    (b : B) (v : Hub) :
    tipAt d t z (linkAt d t z b v).1 (d (b,(sockets (t b) v).1)).2
      (linkAt d t z b v).2 = (b,v) := by
  simp [linkAt,tipAt]

theorem linkAt_injective (hd : Distinct d) (t : B → Bool) (z : E → Bool) (b : B) :
    Function.Injective (linkAt d t z b) := by
  intro v u h
  have hj : (sockets (t b) v).1 = (sockets (t b) u).1 := hd b (Prod.mk.inj h).1
  have hh := tipAt_link d t z b v
  rw [h,hj,tipAt_link] at hh
  exact (Prod.mk.inj hh).2.symm

variable [Fintype E] [DecidableEq E] {k : ℕ}

def colored (F : Frame d none k) (z : E → Bool) (R : B → TableInk Menu)
    (x : Draw E k) : BlockEdge B E → Bool
  | .inl a => paint F z (fun b => (R b).bit) x a
  | .inr (e,j) => sideBit F z x e (false,j)

theorem colored_link (F : Frame d none k) (t : B → Bool) (z : E → Bool)
    (R : B → TableInk Menu) (x : Draw E k) (b : B) (v : Hub) :
    colored F z R x (.inr (linkAt d t z b v)) =
      ((pairedLayout (t b)).stub (pick F (bias F z) b x) v ^^ F.sign x.1 b) := by
  let s := sockets (t b) v
  let p := d (b,s.1)
  have hp : d.symm p = (b,s.1) := d.symm_apply_apply _
  have ha := paint_arm (arm := fun j v => (j,v)) F z
    (y := fun _ m v => socketBit m v.1 v.2) (fun _ _ _ _ => rfl) x p.1 (p.2,s.2)
  simp only [paint,lead,Prod.mk.eta,hp] at ha
  change sideBit F z x p.1 (false,s.2 ^^ (p.2 && z p.1)) = _
  refine Eq.trans ?_ ha.symm
  simp only [pairedLayout,sideBit,reduceCtorEq,↓reduceIte,Bool.false_and,
    Bool.xor_false,Prod.mk.eta,Bool.xor_assoc]
  split
  next he =>
    cases h : p.2
    · rw [← h]
    · simpa [cable,← h] using (F.equal _ _ he).mpr (by simp)
  next => simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem colored_star (F : Frame d none k) (t : B → Bool) (z : E → Bool)
    (R : B → TableInk Menu) (x : Draw E k) (b : B) (v : Hub) :
    colored F z R x ∘ portsAt d t z b v =
      fun j => (R b).starBits (pairedLayout (t b))
        (pick F (bias F z) b x) v j ^^ F.sign x.1 b := by
  funext j
  refine Fin.cases ?_ (fun _ => rfl) j
  exact colored_link F t z R x b v

variable [Fintype B] [DecidableEq B]

/-- Only the block that contains the root can charge a link. -/
def repairs (F : Frame d none k) (t : B → Bool) (z : E → Bool)
    (R : B → TableInk Menu) (r : B) (x : Draw E k) : Finset (BlockEdge B E) :=
  (univ.filter fun a : B × Cell =>
      (R a.1).fix (pick F (bias F z) a.1 x) a.2).image Sum.inl ∪
  (univ.filter fun v =>
      (R r).leadFix (pick F (bias F z) r x) v).image
    (fun v => Sum.inr (linkAt d t z r v))

end
end RailBridge.Branch
