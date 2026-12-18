import CapAlternation
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Assign parity on the double rails

A label has two ports. The permutation gives cycles on the ports.
A function that is constant on each cycle can change all edge
choices on that cycle.

Start with a set of double rails that gives even parity on each
cycle for the other rails. Use a minimal subset with this property.
The remaining double rails then admit independent parity choices.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem support_sum (D : Finset I) (ψ : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (h : I → ZMod 2) :
    ψ (fun i => if i ∈ D then h i else 0) =
      ∑ i ∈ D.filter (fun i => ψ (Pi.single i 1) ≠ 0), h i := by
  have hdecomp : (fun i => if i ∈ D then h i else 0) =
      ∑ i ∈ D, h i • (Pi.single i (1 : ZMod 2) : I → ZMod 2) := by
    ext j
    simp [Pi.single_apply]
  rw [hdecomp, map_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hbit (ψ (Pi.single i 1)) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- A minimal parity correction permits all specified differences on its edges. -/
theorem independent_rails (C : Equiv.Perm (I × Bool)) (B : Finset I)
    (hb : ∀ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) →
      ∑ j, f j = ∑ i ∈ B, (f (i, false) + f (i, true))) :
    ∃ D ⊆ B,
      (∀ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) →
        ∑ j, f j = ∑ i ∈ D, (f (i, false) + f (i, true))) ∧
      ∀ h : I → ZMod 2, ∃ f : I × Bool → ZMod 2,
        (∀ j, f j = f (C j)) ∧ ∀ i ∈ D, f (i, false) + f (i, true) = h i := by
  classical
  let good := fun D : Finset I => ∀ f : I × Bool → ZMod 2,
    (∀ j, f j = f (C j)) → ∑ j, f j = ∑ i ∈ D, (f (i, false) + f (i, true))
  have hne : (B.powerset.filter good).Nonempty := ⟨B, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hb⟩⟩
  obtain ⟨D, hd, hm⟩ := exists_min_image _ Finset.card hne
  obtain ⟨hdb, hgood⟩ := mem_filter.mp hd
  have hsub := mem_powerset.mp hdb
  have hmin (S : Finset I) (hs : S ⊆ D)
      (hz : ∀ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) →
        ∑ i ∈ S, (f (i, false) + f (i, true)) = 0) : S = ∅ := by
    have hrem : good (D \ S) := by
      intro f hf
      rw [hgood f hf, ← sum_sdiff hs, hz f hf, add_zero]
    have hcard := hm (D \ S)
      (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hsub), hrem⟩)
    rw [card_sdiff hs] at hcard
    exact card_eq_zero.mp (by have := card_le_card hs; omega)
  let R : Submodule (ZMod 2) (I → ZMod 2) := {
    carrier := {x | ∃ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) ∧
      ∀ i ∈ D, f (i, false) + f (i, true) = x i}
    zero_mem' := ⟨0, fun _ => rfl, by simp⟩
    add_mem' := by
      rintro x y ⟨a, ha, hea⟩ ⟨b, hb', heb⟩
      refine ⟨a + b, fun j => congrArg₂ (· + ·) (ha j) (hb' j), fun i hi => ?_⟩
      simp only [Pi.add_apply, add_add_add_comm (a (i, false)) (b (i, false)),
        hea i hi, heb i hi]
    smul_mem' := by
      rintro t x ⟨a, ha, hea⟩
      refine ⟨t • a, fun j => congrArg (t • ·) (ha j), fun i hi => ?_⟩
      simp only [Pi.smul_apply, ← smul_add, hea i hi] }
  refine ⟨D, hsub, hgood, fun h => ?_⟩
  change h ∈ R
  apply (Submodule.Quotient.mk_eq_zero R).mp
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
  intro φ
  let ψ := φ.comp R.mkQ
  have hz (a : I → ZMod 2) (ha : a ∈ R) : ψ a = 0 := by
    change φ (R.mkQ a) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr ha, map_zero]
  have hempty : D.filter (fun i => ψ (Pi.single i 1) ≠ 0) = ∅ := by
    refine hmin _ (filter_subset _ _) ?_
    intro f hf
    rw [← support_sum]
    exact hz _ ⟨f, hf, fun i hi => by simp [hi]⟩
  have hz' : ψ (fun i => if i ∈ D then h i else 0) = 0 := by
    rw [support_sum, hempty, sum_empty]
  have hrest : ψ (h - fun i => if i ∈ D then h i else 0) = 0 := by
    exact hz _ ⟨0, fun _ => rfl, fun i hi => by simp [hi]⟩
  rw [map_sub, hz', sub_zero] at hrest
  exact hrest

#print axioms independent_rails

end
end RailBridge
