import TurnMix.Rows
import SquareSwitch.Cube

/-!
# Two factors with alternating colors

Each vertex meets one switch from each factor. The bit on an edge
specifies one of the two matchings of that switch.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

/-- The two factors and their alternating edge colors. -/
structure Switches (g : E → V × V) (I : Type) [DecidableEq I] where
  idx : E → I
  side : I → Bool
  bit : E → Bool
  atStar : ∀ v, ∃ (a : Bool × Bool → E) (j : Bool → I), Function.Injective a ∧
    univ.image a = star g v ∧ (∀ b, side (j b) = b) ∧
    (∀ t, idx (a t) = j t.1) ∧ ∀ t, bit (a t) = t.2

namespace Switches
variable (s : Switches g I) {e z : E} {i : I}

def Square (i : I) := ∀ b, (univ.filter fun e => s.idx e = i ∧ s.bit e = b).card = 2

def first (e : E) := s.side (s.idx e)

def mixed (A : Finset I) (e : E) := s.bit e == decide (s.idx e ∈ A)

def tile (i : I) := univ.filter fun e => s.idx e = i

def active (A : Finset I) (i : I) := s.tile i ∩ color (s.mixed A) true

theorem active_two (A : Finset I) (i : I) (hq : s.Square i) : (s.active A i).card = 2 := by
  rw [show s.active A i =
      univ.filter fun e => s.idx e = i ∧ s.bit e = decide (i ∈ A) by
    ext e
    by_cases h : s.idx e = i <;> simp [active,tile,color,mixed,h]]
  exact hq _

theorem tile_four (i : I) (hq : s.Square i) : (s.tile i).card = 4 := by
  let p (e) := s.bit e = true
  have h : ((s.tile i).filter p).card = 2 := by
    simpa [tile,p,filter_filter] using hq true
  have h' : ((s.tile i).filter fun e => ¬ p e).card = 2 := by
    simpa [tile,p,filter_filter] using hq false
  have := filter_card_add_filter_neg_card_eq_card (s := s.tile i) p
  omega

theorem first_two (v : V) (b : Bool) :
    (color s.first b ∩ star g v).card = 2 := by
  obtain ⟨a,j,ha,hs,hj,hi,hb⟩ := s.atStar v
  have h : color s.first b ∩ star g v = (star g v).filter fun e => s.first e = b := by
    ext
    simp [color,and_comm]
  rw [h,card_filter,← hs,sum_image ha.injOn]
  simp only [first,hi,hj]
  cases b <;> decide

theorem mixed_two (A : Finset I) (v : V) (b : Bool) :
    (color (s.mixed A) b ∩ star g v).card = 2 := by
  obtain ⟨a,j,ha,hs,hj,hi,hb⟩ := s.atStar v
  have h : color (s.mixed A) b ∩ star g v =
      (star g v).filter fun e => s.mixed A e = b := by
    ext
    simp [color,and_comm]
  rw [h,card_filter,← hs,sum_image ha.injOn]
  simp only [mixed,hb,hi,Fintype.sum_prod_type,Fintype.sum_bool]
  generalize decide (j false ∈ A) = d
  generalize decide (j true ∈ A) = c
  cases b <;> cases d <;> cases c <;> decide

theorem parity {x : E → Bool}
    (h : ∀ v, (color x true ∩ star g v).card = 2) : Parity g x := by
  intro v
  have k := h v
  rw [show color x true ∩ star g v = (star g v).filter fun e => x e = true by
    ext; simp [color,and_comm],card_filter] at k
  have he (e : E) : (x e).toNat = if x e = true then 1 else 0 := by cases x e <;> rfl
  simp only [he,k]
  decide

theorem first_parity : Parity g s.first := parity fun v => s.first_two v true

theorem mixed_parity (A : Finset I) : Parity g (s.mixed A) :=
  parity fun v => s.mixed_two A v true

theorem flip (A : Finset I) (i : I) (e : E) :
    s.mixed (A ∆ {i}) e = if s.idx e = i then !(s.mixed A e) else s.mixed A e := by
  by_cases h : s.idx e = i
  · by_cases ht : i ∈ A <;> cases hb : s.bit e <;> simp [mixed,mem_symmDiff,h,ht,hb]
  simp [mixed,mem_symmDiff,h]

theorem next_at {v : V} (he : e ∈ star g v) (A : Finset I) :
    ∃ z ∈ s.active A (s.idx e), z ∈ star g v := by
  obtain ⟨a,j,ha,hs,hj,hi,hb⟩ := s.atStar v
  rw [← hs] at he
  obtain ⟨t,_,rfl⟩ := mem_image.mp he
  refine ⟨a (t.1,decide (j t.1 ∈ A)),?_,hs ▸ mem_image_of_mem _ (mem_univ _)⟩
  simp [active,tile,color,mixed,hb,hi]

theorem at_pair {v : V} (he : e ∈ star g v) (hz : z ∈ star g v) (hne : e ≠ z) :
    (s.idx e = s.idx z ∧ s.bit e ≠ s.bit z) ∨ (s.idx e ≠ s.idx z ∧ s.first e ≠ s.first z) := by
  obtain ⟨a,j,ha,hs,hj,hi,hb⟩ := s.atStar v
  rw [← hs] at he hz
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  obtain ⟨q,_,rfl⟩ := mem_image.mp hz
  simp only [first,hb,hi,hj]
  by_cases h : p.1 = q.1
  · exact .inl ⟨congrArg j h,fun he => hne (congrArg a (Prod.ext h he))⟩
  exact .inr ⟨fun he => h (by simpa [hj] using congrArg s.side he),h⟩

end Switches

end
end RailBridge.SquareSwitch
