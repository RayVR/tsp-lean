import FactorBits

/-!
# Parity after a local cap replacement

The choice on a union of cycles can change to its complement.
The replacement preserves each port degree modulo two.
-/

namespace RailBridge

open Finset

/-- A change on a union of cycles preserves each port parity. -/
theorem replace_parity {I : Type} [Fintype I] [DecidableEq I]
    (C : Equiv.Perm (I × Bool)) (A X Q : Finset (I × Bool))
    (hc : ∀ j, j ∈ X ↔ C j ∈ X)
    (hq : Q ∈ ({A ∩ X, X \ (A ∩ X)} : Finset (Finset (I × Bool)))) :
    ∀ j, (portDegree C ((A \ X) ∪ Q) j : ZMod 2) =
      (portDegree C A j : ZMod 2) := by
  rcases mem_insert.mp hq with hq | hq
  · rw [hq]
    have hset : (A \ X) ∪ (A ∩ X) = A := by
      ext j
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    rw [hset]
    exact fun _ ↦ rfl
  · rw [mem_singleton.mp hq]
    intro j
    have htwo : (2 : ZMod 2) = 0 := by decide
    have hx : C.symm j ∈ X ↔ j ∈ X := by
      simpa using hc (C.symm j)
    by_cases hjx : j ∈ X
    · have hsx : C.symm j ∈ X := hx.mpr hjx
      by_cases hja : j ∈ A <;> by_cases hsa : C.symm j ∈ A <;>
        simp [portDegree, hjx, hsx, hja, hsa, htwo]
    · have hsx : C.symm j ∉ X := fun h ↦ hjx (hx.mp h)
      simp [portDegree, hjx, hsx]

#print axioms RailBridge.replace_parity

end RailBridge
