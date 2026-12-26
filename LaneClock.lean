import HubSteps
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A clock for all pairs of lanes

The first half has a time for each rotation through the center.
The second half has a time for each final cycle.
One unused time gives an odd period.
-/

namespace RailBridge.Lanes
open Finset Equiv Equiv.Perm
noncomputable section
local notation "𝔽" => ZMod 2

variable {K : Type} [Fintype K]

abbrev Time (K : Type) [Fintype K] := Fin (2 * Fintype.card (K × K) + 1)

def front (p : K × K) : Time K :=
  ⟨(Fintype.equivFin (K × K) p).val,by have := (Fintype.equivFin (K × K) p).isLt; omega⟩

def rear (p : K × K) : Time K :=
  ⟨Fintype.card (K × K) + (Fintype.equivFin (K × K) p).val,by
    have := (Fintype.equivFin (K × K) p).isLt
    omega⟩

theorem front_injective : Function.Injective (front (K := K)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext (congrArg (fun t : Time K => t.val) h))

theorem rear_injective : Function.Injective (rear (K := K)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

theorem front_lt_rear (p q : K × K) : front p < rear q := by
  apply lt_of_lt_of_le (b := Fintype.card (K × K)) (α := ℕ)
  · exact (Fintype.equivFin _ p).isLt
  exact Nat.le_add_right _ _

theorem rear_lt_last (p : K × K) : rear p < Fin.last (2 * Fintype.card (K × K)) := by
  change Fintype.card (K × K) + (Fintype.equivFin _ p).val < 2 * Fintype.card (K × K)
  have := (Fintype.equivFin _ p).isLt
  omega

/-- The clock advances all lanes in parallel. -/
def clock (K : Type) [Fintype K] : Perm (Option K × Time K) :=
  (Equiv.refl (Option K)).prodCongr (finRotate _)

theorem clock_apply (x : Option K) (t : Time K) : clock K (x,t) = (x,finRotate _ t) := rfl

theorem clock_power (K : Type) [Fintype K] : clock K ^ (2 * Fintype.card (K × K) + 1) = 1 := by
  apply Perm.ext
  rintro ⟨x,t⟩
  have ha (n : ℕ) : (clock K ^ n) (x,t) = (x,t + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply,ih,clock_apply,finRotate_succ_apply,Nat.cast_succ,add_assoc]
  rw [ha,Fin.natCast_eq_zero.mpr (dvd_refl _),add_zero]
  rfl

theorem on_clock {A : Type} {f : Option K × Time K → A}
    (h : ∀ p, f (clock K p) = f p) (x : Option K) (t : Time K) : f (x,t) = f (x,0) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    have hh := h (x,t.castSucc)
    rw [clock_apply,show finRotate _ t.castSucc = t.succ from finRotate_of_lt t.isLt] at hh
    exact hh.trans ih

variable [DecidableEq K]

/-- Each phase acts on the lane and leaves the time unchanged. -/
def changeLane : Time K → Perm (Option K) :=
  Function.extend front (fun p => hub p.1 p.2)
    (Function.extend rear (fun p => if p.1 = p.2 then 1 else finish p.1 p.2) (fun _ => 1))

theorem change_front (i j : K) : changeLane (front (i,j)) = hub i j :=
  front_injective.extend_apply _ _ _

theorem change_rear (i k : K) :
    changeLane (rear (i,k)) = if i = k then 1 else finish i k := by
  unfold changeLane
  rw [Function.extend_apply' _ _ _ (by
    rintro ⟨p,hp⟩
    exact (front_lt_rear p (i,k)).ne hp),rear_injective.extend_apply]

theorem change_power (t : Time K) : changeLane t ^ (3 * (Fintype.card K - 2)) = 1 := by
  by_cases ha : ∃ p, front p = t
  · obtain ⟨⟨i,j⟩,rfl⟩ := ha
    rw [change_front,pow_mul,hub_power,one_pow]
  by_cases hb : ∃ p, rear p = t
  · obtain ⟨⟨i,k⟩,rfl⟩ := hb
    rw [change_rear]
    by_cases hik : i = k
    · rw [if_pos hik,one_pow]
    rw [if_neg hik,Nat.mul_comm,pow_mul,finish_power hik,one_pow]
  rw [changeLane,Function.extend_apply' _ _ t ha,Function.extend_apply' _ _ t hb,one_pow]

#print axioms change_power
#print axioms clock_power

/-- Group the first rotations by their initial letter. -/
def groupAt (u : K) (p : Option K × Time K) : K :=
  Function.extend front Prod.fst (fun _ => u) p.2

def change (K : Type) [Fintype K] [DecidableEq K] : Perm (Option K × Time K) :=
  prodCongrLeft changeLane

/-- Any group can connect all lanes. -/
theorem clock_links [Nontrivial K] (u : K) :
    Links (clock K) (clock K * change K) (groupAt u) := by
  intro i f hf hg
  have he (j : K) (x : Option K) : f (hub i j x,0) = f (x,0) := by
    let t := front (i,j)
    have ht : groupAt u (x,t) = i := front_injective.extend_apply _ _ (i,j)
    have hv := hg (x,t) ht
    rw [mul_apply,hf,change,prodCongrLeft_apply,on_clock hf,on_clock hf x] at hv
    simpa only [t,change_front] using hv
  have ha (x : Option K) : f (x,0) = f (none,0) := by
    cases x with
    | none => rfl
    | some j =>
      by_cases h : i = j
      · subst j
        obtain ⟨l,hl⟩ := exists_ne i
        simpa only [hub_start hl.symm] using (he l (some i)).symm
      simpa only [hub_center h] using he j none
  rintro ⟨x,s⟩ ⟨y,t⟩
  rw [on_clock hf,on_clock hf y,ha x,ha y]

#print axioms clock_links

end
end RailBridge.Lanes
