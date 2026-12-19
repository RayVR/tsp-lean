import PetersenRotor
import RailSlots

/-!
# Petersen port rotations

A Petersen automorphism sends rail zero to the selected rail.
It maps paths to paths and cap edges to cap edges.
-/

namespace Petersen.Rotation

open RailBridge.Subdivision

noncomputable section

private def rotateEdgeFun : Petersen.Edge → Petersen.Edge :=
  ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10]

private def rotatePortFun (p : Petersen.Port) : Petersen.Port :=
  (rotateEdgeFun p.1, p.2)

private def rotatePort : Equiv.Perm Petersen.Port :=
  Equiv.ofBijective rotatePortFun (by decide +kernel)

private def spokePortFun (p : Petersen.Port) : Petersen.Port :=
  if p.2 then
    ![(5, true), (10, true), (7, false), (1, false), (0, false),
      (4, false), (13, false), (12, true), (2, true), (6, true),
      (9, true), (8, false), (14, true), (3, true), (11, true)] p.1
  else
    ![(5, false), (10, false), (7, true), (1, true), (0, true),
      (4, true), (13, true), (12, false), (2, false), (6, false),
      (9, false), (8, true), (14, false), (3, false), (11, false)] p.1

private def spokePort : Equiv.Perm Petersen.Port :=
  Equiv.ofBijective spokePortFun (by decide +kernel)

private def innerPortFun (p : Petersen.Port) : Petersen.Port :=
  if p.2 then
    ![(10, false), (5, false), (0, true), (1, true), (7, true),
      (12, true), (13, false), (4, false), (6, true), (2, true),
      (9, false), (11, false), (3, false), (14, false), (8, true)] p.1
  else
    ![(10, true), (5, true), (0, false), (1, false), (7, false),
      (12, false), (13, true), (4, true), (6, false), (2, false),
      (9, true), (11, true), (3, true), (14, true), (8, false)] p.1

private def innerPort : Equiv.Perm Petersen.Port :=
  Equiv.ofBijective innerPortFun (by decide +kernel)

/-- The port permutation that sends rail zero to rail `i`. -/
def portMove (i : Petersen.Edge) : Equiv.Perm Petersen.Port :=
  ![1, rotatePort, rotatePort ^ 2, rotatePort ^ 3, rotatePort ^ 4,
    spokePort, rotatePort * spokePort, rotatePort ^ 2 * spokePort,
    rotatePort ^ 3 * spokePort, rotatePort ^ 4 * spokePort,
    innerPort, rotatePort * innerPort, rotatePort ^ 2 * innerPort,
    rotatePort ^ 3 * innerPort, rotatePort ^ 4 * innerPort] i

/-- The induced edge permutation. -/
def edgeMove (i : Edge) : Equiv.Perm Edge :=
  Equiv.ofBijective (fun u => (portMove i (u, false)).1) (by revert i; decide +kernel)

/-- The cap arc label after a possible reversal. -/
def capLabel (i : Petersen.Edge) (p : Petersen.Port) : Petersen.Port :=
  if portMove i (Petersen.rotor p) = Petersen.rotor (portMove i p) then
    portMove i p
  else
    portMove i (Petersen.rotor p)

theorem rotor_symm_eq (p : Petersen.Port) :
    Petersen.rotor.symm p = Petersen.rotor (Petersen.rotor p) := by
  apply Petersen.rotor.injective
  rw [Petersen.rotor.apply_symm_apply]
  exact (Petersen.rotor_three p).symm

theorem edgeMove_zero (i : Petersen.Edge) : edgeMove i 0 = i := by
  revert i
  decide +kernel

theorem portMove_fiber (i : Petersen.Edge) (p : Petersen.Port) :
    (portMove i p).1 = edgeMove i p.1 := by
  revert i p
  decide +kernel

theorem portMove_rail (i : Petersen.Edge) (u : Petersen.Edge) :
    (portMove i (u, false) = (edgeMove i u, false) ∧
        portMove i (u, true) = (edgeMove i u, true)) ∨
      (portMove i (u, false) = (edgeMove i u, true) ∧
        portMove i (u, true) = (edgeMove i u, false)) := by
  revert i u
  decide +kernel

theorem portMove_cap (i : Petersen.Edge) (p : Petersen.Port) :
    (portMove i p = capLabel i p ∧
        portMove i (Petersen.rotor p) = Petersen.rotor (capLabel i p)) ∨
      (portMove i p = Petersen.rotor (capLabel i p) ∧
        portMove i (Petersen.rotor p) = capLabel i p) := by
  revert i p
  decide +kernel

private theorem capLabel_pair (i : Petersen.Edge) (p : Petersen.Port) :
    (capLabel i p = portMove i p ∧
        capLabel i (Petersen.rotor.symm p) =
          Petersen.rotor.symm (portMove i p)) ∨
      (capLabel i p = Petersen.rotor.symm (portMove i p) ∧
        capLabel i (Petersen.rotor.symm p) = portMove i p) := by
  rw [rotor_symm_eq, rotor_symm_eq (portMove i p)]
  revert i p
  decide +kernel

theorem capLabel_sum (i : Petersen.Edge) (b : Petersen.Port → ℕ)
    (p : Petersen.Port) :
    b (capLabel i p) + b (capLabel i (Petersen.rotor.symm p)) =
      b (portMove i p) + b (Petersen.rotor.symm (portMove i p)) := by
  rcases capLabel_pair i p with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, Nat.add_comm]

private theorem cap_bij : ∀ i, Function.Bijective (capLabel i) := by
  decide +kernel

/-- The port test permits the short path at the image of rail zero. -/
theorem move_budget (i : Edge) (L : Edge → ℕ) {k : ℕ}
    (h : PortBudget (L ∘ edgeMove i) rotor k) : PortBudget L rotor k := by
  obtain ⟨a, b, ha, hb, he, hc⟩ := h
  let f := edgeMove i
  let e := portMove i
  let c : Equiv.Perm Port :=
    Equiv.ofBijective (capLabel i) (cap_bij i)
  let A := fun j u => a j (f.symm u)
  let B := fun j p => b j (c.symm p)
  have ha' (j u) : A j (f u) = a j u := by simp only [A, Equiv.symm_apply_apply]
  have hb' (j p) : B j (capLabel i p) = b j p := by
    exact congrArg (b j) (c.symm_apply_apply p)
  refine ⟨A, B, ?_, fun p => hb (c.symm p), ?_, ?_⟩
  · intro u
    obtain ⟨v, rfl⟩ := f.surjective u
    simpa only [ha', Function.comp_apply] using ha v
  · intro j p
    obtain ⟨q, rfl⟩ := e.surjective p
    have hf : (e q).1 = f q.1 := portMove_fiber i q
    have hs : B j (e q) + B j (rotor.symm (e q)) = b j q + b j (rotor.symm q) := by
      exact (capLabel_sum i (B j) q).symm.trans (by rw [hb', hb'])
    rw [hf, ha', add_assoc, hs, ← add_assoc]
    exact he j q
  intro j g hg ht p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  apply hc j (g ∘ e) _ _ p q
  · intro u hu
    have hu' := hg (f u) (by rwa [ha'])
    change g (portMove i (u, false)) = g (portMove i (u, true))
    rcases portMove_rail i u with h | h
    · rw [h.1,h.2]
      exact hu'
    rw [h.1,h.2]
    exact hu'.symm
  · intro u hu
    have hu' := ht (capLabel i u) (by rwa [hb'])
    change g (portMove i u) = g (portMove i (rotor u))
    rcases portMove_cap i u with h | h
    · rw [h.1,h.2]
      exact hu'
    rw [h.1,h.2]
    exact hu'.symm

#print axioms move_budget

end
end Petersen.Rotation
