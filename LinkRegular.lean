import LinkCut

/-!
# Closed graph transport and single boundaries

A vertex bijection and an edge bijection keep each Boolean boundary and the closed cut conditions.
A four-regular loopless graph has boundary four on each single vertex indicator.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V W E F : Type} [Fintype E] [Fintype F]
    {g : E → V × V} {h : F → W × W}

theorem Carries.boundary_eq {u : V ≃ W} {d : E ≃ F}
    (he : Carries g h u d) (f : W → Bool) :
    boundary h f = boundary g (f ∘ u) := by
  rw [boundary, boundary, ← Equiv.sum_comp d (fun e => jump (f (h e).1) (f (h e).2))]
  refine sum_congr rfl fun e _ => ?_
  rcases he e with hh | hh <;> rw [hh]
  · rfl
  · simp [jump, eq_comm]

theorem Carries.closed {u : V ≃ W} {d : E ≃ F}
    (he : Carries g h u d)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v f, (∀ u, f u = true ↔ u = v) → boundary g f = 4)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) :
    (∀ e, (h e).1 ≠ (h e).2) ∧
    (∀ v f, (∀ w, f w = true ↔ w = v) → boundary h f = 4) ∧
    (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary h f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    obtain ⟨e, rfl⟩ := d.surjective e
    rcases he e with hh | hh <;> rw [hh]
    · exact fun h' => hl e (u.injective h')
    · exact fun h' => hl e (u.injective h'.symm)
  · intro v f hf
    rw [he.boundary_eq f]
    exact hs (u.symm v) (f ∘ u) fun x => by
      rw [Function.comp_apply, hf (u x), Equiv.apply_eq_iff_eq_symm_apply]
  · intro f hf
    obtain ⟨v, w, hvw⟩ := hf
    rw [he.boundary_eq f]
    exact hc (f ∘ u) ⟨u.symm v, u.symm w, by simpa using hvw⟩

omit [Fintype F] in
theorem single_boundary [Fintype V] [DecidableEq V]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v)
    (v : V) (f : V → Bool) (hf : ∀ u, f u = true ↔ u = v) : boundary g f = 4 := by
  let q : V → ℕ := fun u => if u = v then 1 else 0
  have hq := hr q
  have hsum : (∑ u, q u) = 1 := by simp [q]
  rw [hsum, mul_one] at hq
  rw [← hq]
  have hfeq (u : V) : f u = decide (u = v) := by
    cases hu : f u <;> simpa [hu] using hf u
  refine sum_congr rfl fun e _ => ?_
  simp only [jump, q, hfeq]
  by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v <;> simp [h1, h2]
  exact (hl e (h1.trans h2.symm)).elim

#print axioms Carries.boundary_eq
#print axioms Carries.closed
#print axioms single_boundary

end RailBridge.TwoPort

/-!
# Regular shores and port permutations

A vertex bijection, an edge bijection, and a port permutation keep the `RegularShore` condition.
The proof compares each Boolean outlet on the edges and the ports.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F}

omit [DecidableEq E] [DecidableEq F] in
private theorem outlet_carries {u : V ≃ W} {d : E ≃ F} {π : Equiv.Perm Port}
    (he : Carries g h u d) (ha : ∀ p, u (a p) = b (π p)) (f : W → Bool) :
    outlet h (b ∘ numberPorts) f = outlet g (a ∘ numberPorts) (f ∘ u) := by
  rw [outlet_ports, outlet_ports, he.boundary_eq f,
    ← Equiv.sum_comp π (fun p => (f (b p)).toNat)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← ha p]
  rfl

omit [DecidableEq E] [DecidableEq F] in
theorem Carries.regular {u : V ≃ W} {d : E ≃ F} {π : Equiv.Perm Port}
    (he : Carries g h u d) (ha : ∀ p, u (a p) = b (π p))
    (hg : RegularShore g (a ∘ numberPorts)) :
    RegularShore h (b ∘ numberPorts) where
  loopless e := by
    obtain ⟨e, rfl⟩ := d.surjective e
    rcases he e with hh | hh <;> rw [hh]
    · exact fun h' => hg.loopless e (u.injective h')
    · exact fun h' => hg.loopless e (u.injective h'.symm)
  single w f hf := by
    rw [outlet_carries he ha f]
    exact hg.single (u.symm w) (f ∘ u) fun v => by
      rw [Function.comp_apply, hf (u v), Equiv.apply_eq_iff_eq_symm_apply]
  cut f hf := by
    obtain ⟨w, hw⟩ := hf
    rw [outlet_carries he ha f]
    exact hg.cut (f ∘ u) ⟨u.symm w, by simpa using hw⟩

#print axioms Carries.regular

end RailBridge.TwoPort
