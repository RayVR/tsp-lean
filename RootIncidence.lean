import RootWiring
import RootChoice
import TriangleWiring
import PinIncidence

/-!
# Cut parity at the root ports

Each open port has the parity of its root port.
Each internal wire has the parity of its dart bit.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- The root port bit at a slot is equal to the root bit on that incidence. -/
theorem rootPorts_eq_incidence (R : Equiv.Perm (I × Bool)) (D : Finset I)
    (r : I) (s : Fin 3) (o : I → Bool) (i : I) (q : Fin 4) :
    rootPorts R D r s o i q = rootBit R D r s o (incidence R i q) := by
  fin_cases q <;> rfl

/-- The wiring gives the even condition of ParityRule. -/
theorem root_incidence (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (ρ : Child r → Equiv.Perm (Fin 4))
    (D : Finset I) (s : Fin 3) (o : I → Bool)
    (a : Pattern) (t : Child r → Pattern)
    (ha : ∀ j, parity a j = rootPorts R D r s o r j)
    (ht : ∀ i j, parity (t i) (ρ i j) = rootPorts R D r s o i.val j) :
    ∀ f : Child r × Fin 4 → Bool,
      Even ((∑ i, pins (t i) (fun j => f (i,j))) +
        (crossing (openWire R r ρ) (fun b => if rootBit R D r s o b.val then 1 else 0) f +
          pins a (f ∘ openPorts R r hR htri ρ))) := by
  intro f
  refine pin_balance (open_bijective R r hR htri ρ) a t
    (fun b => if rootBit R D r s o b.val then 1 else 0) ?_ ?_ f
  · intro j
    let q := openPorts R r hR htri ρ j
    calc
      parity (t q.1) q.2
          = parity (t q.1) (ρ q.1 ((ρ q.1).symm q.2)) := by
              rw [Equiv.apply_symm_apply]
      _ = rootPorts R D r s o q.1.val ((ρ q.1).symm q.2) := ht q.1 _
      _ = rootBit R D r s o (incidence R q.1.val ((ρ q.1).symm q.2)) :=
            rootPorts_eq_incidence R D r s o _ _
      _ = rootBit R D r s o (incidence R r j) := by
            rw [open_incidence R r hR htri ρ j]
      _ = rootPorts R D r s o r j := (rootPorts_eq_incidence R D r s o r j).symm
      _ = parity a j := (ha j).symm
  · intro b
    have h1 : parity (t (openWire R r ρ b).1.1) (openWire R r ρ b).1.2 =
        rootBit R D r s o b.val := by
      dsimp only [openWire]
      rw [ht, rootPorts_eq_incidence]
      rcases b with ⟨⟨i, c⟩, hi, hRi⟩
      cases c <;> rfl
    have h2 : parity (t (openWire R r ρ b).2.1) (openWire R r ρ b).2.2 =
        rootBit R D r s o b.val := by
      dsimp only [openWire]
      rw [ht, rootPorts_eq_incidence]
      have hinc : incidence R (R b.val).1 (if (R b.val).2 then 3 else 1) = b.val := by
        have h' : ∀ p : I × Bool, incidence R p.1 (if p.2 then 3 else 1) = R (R p) := by
          rintro ⟨i, c⟩
          cases c <;> rfl
        rw [h', htri]
      rw [hinc]
    rw [h1, h2]
    cases hc : rootBit R D r s o b.val <;> simp [hc]

#print axioms rootPorts_eq_incidence
#print axioms root_incidence

end
end CutParityLaw.Triangles
