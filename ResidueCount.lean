import JointFee
import Mathlib.Data.ZMod.Basic

/-!
# Part sums with a fixed modulus

Put a unit label at each representative of a fine partition.
One correction in each coarse part retains its old total.
In a partition with zero sums, each part that avoids corrections
contains at least one modulus of fine parts.
-/

namespace RailBridge.Residues
open Finset
noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] {g p b : V → V}

def count (p : V → V) := #(univ.image p)

/-- The value on a part is unchanged at its representative. -/
def Respects (g p : V → V) : Prop := ∀ v, g (p v) = g v

omit [Fintype V] [DecidableEq V] in
theorem Respects.trans (hg : Respects g p) (hp : Respects p b) : Respects g b := by
  intro v
  rw [← hg (b v),hp,hg]

def mass (p : V → V) (d : V → G) (y : V) := ∑ x ∈ univ.filter (fun x => p x = y), d x

theorem mass_total (p : V → V) (d : V → G) : (∑ v, mass p d v) = ∑ v, d v :=
  sum_fiberwise univ p d

theorem mass_combine (hg : Respects g b) (d : V → G) (y : V) :
    mass g (mass b d) y = mass g d y := by
  rw [mass,show mass g d y = _ from (sum_fiberwise (univ.filter (fun v => g v = y)) b d).symm]
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold mass
  by_cases hx : g x = y
  · rw [if_pos hx]
    congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨by rw [← hg v,h,hx],h⟩,fun h => h.2⟩
  rw [if_neg hx]
  symm
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  exact (hx (by rw [← hv',hg,(mem_filter.mp hv).2])).elim

/-- Put one on the representatives of p. Correct the old sums on the representatives of b. -/
def renew (p b : V → V) {q : ℕ} (d : V → ZMod q) (v : V) :=
  (if v ∈ univ.image p then 1 else 0) +
    mass b (fun w => d w - if w ∈ univ.image p then 1 else 0) v

variable {q : ℕ} {d : V → ZMod q}

theorem renew_total (p b : V → V) (d : V → ZMod q) :
    (∑ v, renew p b d v) = ∑ v, d v := by
  simp only [renew,sum_add_distrib,mass_total,sum_sub_distrib,add_sub_cancel]

theorem renew_mass (p : V → V) (hg : Respects g b) (d : V → ZMod q) :
    mass g (renew p b d) = mass g d := by
  funext y
  let z := fun w => d w - if w ∈ univ.image p then 1 else 0
  rw [mass]
  simp only [renew,sum_add_distrib]
  rw [show (∑ v ∈ univ.filter (fun v => g v = y), mass b z v) = _ from mass_combine hg z y]
  simp only [mass,z,sum_sub_distrib,add_sub_cancel]

/-- Use the least positive representative. Zero contributes one full turn. -/
def arc {q : ℕ} (x : ZMod q) : ℕ := if x = 0 then q else x.val

/-- Add the lengths of the arcs for the nonempty parts. -/
def perimeter (p : V → V) (d : V → ZMod q) := ∑ j ∈ univ.image p, arc (mass p d j)

variable [NeZero q]

theorem arc_cast (x : ZMod q) : (arc x : ZMod q) = x := by
  by_cases hx : x = 0
  · simp [arc,hx]
  simp [arc,hx]

theorem arc_pos (x : ZMod q) : 0 < arc x := by
  by_cases hx : x = 0
  · simp [arc,hx,NeZero.pos q]
  rw [arc,if_neg hx]
  exact Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx)

omit [NeZero q] in
theorem arc_le {x : ZMod q} {m : ℕ} (hp : 0 < m) (he : (m : ZMod q) = x) :
    arc x ≤ m := by
  subst x
  unfold arc
  split
  · next h => exact Nat.le_of_dvd hp ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [ZMod.val_natCast]
  exact Nat.mod_le _ _

/-- A coarser partition can only decrease the perimeter. -/
theorem perimeter_mono (hg : Respects g p) (d : V → ZMod q) :
    perimeter g d ≤ perimeter p d := by
  let A := univ.image p
  have hm (i : V) (_ : i ∈ A) : g i ∈ univ.image g := mem_image_of_mem _ (mem_univ _)
  rw [perimeter,perimeter,← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun i hi => arc_le ?_ ?_
  · obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact sum_pos (fun _ _ => arc_pos _) ⟨p v,
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hg v⟩⟩
  rw [Nat.cast_sum]
  simp only [arc_cast]
  rw [← mass_combine hg d i]
  conv_rhs => unfold mass
  refine sum_subset (filter_subset_filter _ (subset_univ A)) fun x hxi hx => ?_
  exact sum_eq_zero fun v hv => (hx (mem_filter.mpr
    ⟨mem_image.mpr ⟨v,mem_univ _,(mem_filter.mp hv).2⟩,(mem_filter.mp hxi).2⟩)).elim

omit [NeZero q] in
theorem perimeter_zero (hz : mass g d = 0) : perimeter g d = q * count g := by
  simp [perimeter,hz,arc,count,mul_comm]

/-- A part with a correction contributes at most one full turn.
All other parts together cost at most the number of fine parts. -/
theorem renew_length (hp : Respects g p) (b : V → V) (d : V → ZMod q) :
    perimeter g (renew p b d) ≤ count p + q * count b := by
  let A := univ.image p
  let B := (univ.image b).image g
  have hc (y : V) (hy : y ∈ univ.image g) :
      arc (mass g (renew p b d) y) ≤ #(A.filter (fun v => g v = y)) +
        (if y ∈ B then q else 0) := by
    by_cases hn : y ∈ B
    · rw [if_pos hn]
      refine le_trans ?_ (Nat.le_add_left _ _)
      unfold arc
      split
      · exact le_rfl
      exact ZMod.val_le _
    rw [if_neg hn,add_zero]
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    have he (w : V) (hw : w ∈ univ.filter (fun x => g x = g v)) :
        renew p b d w = if w ∈ A then 1 else 0 := by
      unfold renew
      refine add_eq_left.mpr (sum_eq_zero fun x hx => ?_)
      have hx' : b x = w := (mem_filter.mp hx).2
      exact (hn (mem_image.mpr ⟨w,mem_image.mpr ⟨x,mem_univ x,hx'⟩,(mem_filter.mp hw).2⟩)).elim
    refine arc_le (card_pos.mpr ⟨p v,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_univ _),hp v⟩⟩) ?_
    have ht : (univ.filter (fun x => g x = g v)).filter (fun w => w ∈ A) =
        A.filter (fun w => g w = g v) := by ext; simp [and_comm]
    rw [mass,sum_congr rfl he,sum_boole,ht]
  refine (sum_le_sum hc).trans ?_
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter,← sum_filter,sum_const,smul_eq_mul,
    mul_comm _ q]
  refine Nat.add_le_add (card_filter_le _ _) (Nat.mul_le_mul_left _ ?_)
  exact (card_le_card (show _ ⊆ B from fun _ h => (mem_filter.mp h).2)).trans card_image_le

#print axioms perimeter_mono
#print axioms renew_length

end
end RailBridge.Residues
