import ConditionalPorts
import DirectedFlux

/-!
Each row and its complement have zero flux at the root.
The child flow is equal to the difference at its two adjacent parent slots.
-/

namespace DirectedGap

variable {r : ℕ}

theorem entry_flux (neg : Bool) (r k : ℕ) (q : Index (Wire r k))
    (x : Ends (Inside r k) → Bool) :
    flux (wiring r k) (fun e => cap neg (entry r k q e)) x =
      due neg (direction r k) q *
        ((if x (.inl false) then 1 else 0) - (if x (.inl true) then 1 else 0)) := by
  induction k with
  | zero =>
    change Index (Step r) at q
    change (Ends (Fin r) → Bool) at x
    change flux (rows (fun (i : Fin r) _ => i))
      (fun e => cap neg ((basePattern q).entry e.1 e.2)) x = _
    rw [rows_flux]
    have h := path_flux _ _ _ (base_difference neg q)
      (if x (.inl false) then 1 else 0) (if x (.inl true) then 1 else 0)
      (fun i => if x (.inr i) then 1 else 0) (fun i => if x (.inr i) then 1 else 0)
    simpa only [sub_self,mul_zero,Finset.sum_const_zero,add_zero] using h
  | succ k ih =>
    change Index (Bundle r (Wire r k)) at q
    change (Ends (Children r (Inside r k)) → Bool) at x
    let d := direction r k
    let P := pattern slot d q
    let a := fun j => cap neg (P.entry false j)
    let b := fun j => cap neg (P.entry true j)
    let y := fun (i : Fin r) v => x (.inr (i,v))
    let X := fun i => if y i (.inl false) then (1:ℤ) else 0
    let Y := fun i => if y i (.inl true) then (1:ℤ) else 0
    change flux (block (wiring r k))
      (fun e => cap neg (liftRow slot d (entry r k) q e)) x = _
    rw [block_flux]
    refine Eq.trans (congrArg (HAdd.hAdd (_ : ℤ)) (Finset.sum_congr rfl fun i _ => ?_))
      (path_flux a b _ (pattern_difference neg slot d q) _ _ X Y)
    have h := ih (child slot d q i) (y i)
    rw [(contact (slot_ports r) neg d q i false).1] at h
    exact h

theorem moment_flux [NeZero r] (hr : 6 ≤ r) (k : ℕ) (e : Arc r k) (neg : Bool)
    (x : Vertex r k → Bool) :
    flux (network r k) (fun f => cap neg (moment r k e f)) x = 0 := by
  let d := direction r k
  let q : Index (Arc r k) := .localArc e
  let P := pattern cyclic d q
  let a := fun j => cap neg (P.entry false j)
  let b := fun j => cap neg (P.entry true j)
  let X := fun i => if x (i,.inl false) then (1:ℤ) else 0
  let Y := fun i => if x (i,.inl true) then (1:ℤ) else 0
  unfold network
  rw [ring_flux]
  refine Eq.trans (congrArg (HAdd.hAdd (_ : ℤ)) (Finset.sum_congr rfl fun i _ => ?_))
    (circle_flux a b _ (pattern_difference neg cyclic d q) X Y)
  have h := entry_flux neg r k (child cyclic d q i) (fun v => x (i,v))
  rw [(contact (cyclic_ports hr) neg d q i false).1] at h
  exact h

#print axioms moment_flux

end DirectedGap
