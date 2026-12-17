import DirectedStrength
import DirectedVariation

/-!
The conditional rows and their complements satisfy all cut inequalities.
The proof uses the same local inequalities at each depth.
-/

namespace DirectedGap

theorem entry_variation (neg : Bool) (r k : ℕ) (q : Index (Wire r k)) :
    Vary (wiring r k) (fun e => cap neg (entry r k q e)) (quota neg)
      (charge neg (direction r k) q) := by
  induction k with
  | zero =>
    change Index (Step r) at q
    let P := basePattern q
    exact vary_rows (fun e => cap neg (P.entry e.1 e.2)) (single neg P) (double neg P)
      (single_le neg P) (double_le neg P) (base_charge neg q) (double_ge neg P)
  | succ k ih =>
    change Index (Bundle r (Wire r k)) at q
    let d := direction r k
    let P := pattern slot d q
    let w := fun e => cap neg (liftRow slot d (entry r k) q e)
    let M := fun i => charge neg d (child slot d q i)
    have h (i : Fin r) (b : Bool) := (contact (slot_ports r) neg d q i b).2
    exact vary_block (wiring r k) w (single neg P) (double neg P) M
      (fun i => ih (child slot d q i)) (single_le neg P) (double_le neg P)
      (pattern_charge neg slot d q) (double_ge neg P)
      (fun i => (h i false).1) (fun i => (h i false).2.1) (fun i => (h i false).2.2)
      (fun i => (h i true).1) (fun i => (h i true).2.1) (fun i => (h i true).2.2)

variable {r : ℕ} [NeZero r]

theorem moment_variation (hr : 6 ≤ r) (k : ℕ) (e : Arc r k) (neg : Bool)
    (x : Vertex r k → Bool) (hx : ∃ u v, x u ≠ x v) :
    2 * quota neg ≤ variation (network r k) (fun f => cap neg (moment r k e f)) x := by
  let d := direction r k
  let q : Index (Arc r k) := .localArc e
  let P := pattern cyclic d q
  let M := fun i => charge neg d (child cyclic d q i)
  have h (b : Bool) (i : Fin r) := (contact (cyclic_ports hr) neg d q i b).2
  exact vary_ring hr (wiring r k) (fun f => cap neg (moment r k e f)) (double neg P) M
    (fun i => entry_variation neg r k (child cyclic d q i))
    (fun i => charge_ge neg d (child cyclic d q i)) (by cases neg <;> decide)
    (double_le neg P) (double_ge neg P)
    (fun b i => (h b i).1) (fun b i => (h b i).2.1) (fun b i => (h b i).2.2) x hx

/-- Each nonconstant cut has two or more arcs in each direction. -/
theorem network_cuts (hr : 6 ≤ r) (k : ℕ) (x : Vertex r k → Bool)
    (hx : ∃ u v, x u ≠ x v) :
    (2:ℝ) ≤ ∑ e,
      if x (network r k e).1 = true ∧ x (network r k e).2 = false then (1:ℝ) else 0 := by
  have h := unit_variation k (.inl (false,0)) x
    (fun neg => moment_variation hr k _ neg x hx)
  have ht : (4:ℝ) ≤ (variation (network r k) (fun _ => 1) x : ℝ) := by exact_mod_cast h
  rw [out_count _ _ (unit_flux hr k x)] at ht
  linarith

theorem network_spanning (hr : 6 ≤ r) (k : ℕ) :
    Spanning (network r k) (fun _ => 1) :=
  ⟨unit_flux hr k, fun x hx =>
    (show 2 ≤ 4 by decide).trans (unit_variation k (.inl (false,0)) x
      (fun neg => moment_variation hr k _ neg x hx))⟩

#print axioms moment_variation
#print axioms network_cuts
#print axioms network_spanning

end DirectedGap
