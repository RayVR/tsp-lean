import LinkCore
import ShoreCuts

/-!
# The two sides of a cut with two internal edges

In a regular shore each side of such a cut keeps two of the four initial ports.
The cut edges supply the other two ports of each smaller shore.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

noncomputable def numberPorts : Fin 4 ≃ Port :=
  (Fintype.equivFinOfCardEq (α := Port) (n := 4) (by decide)).symm

variable {V W E F : Type}

/-- The order of the two endpoints has no effect. -/
def Carries (g : E → V × V) (h : F → W × W) (u : V ≃ W) (d : E ≃ F) : Prop :=
  ∀ e, h (d e) = (u (g e).1, u (g e).2) ∨ h (d e) = (u (g e).2, u (g e).1)

theorem Carries.symm {g : E → V × V} {h : F → W × W} {u : V ≃ W} {d : E ≃ F}
    (he : Carries g h u d) : Carries h g u.symm d.symm := by
  intro e
  rcases he (d.symm e) with hh | hh
  · rw [Equiv.apply_symm_apply] at hh
    left
    conv_rhs => rw [hh]
    simp
  · rw [Equiv.apply_symm_apply] at hh
    right
    conv_rhs => rw [hh]
    simp

variable [Fintype E]

theorem outlet_ports (g : E → V × V) (a : Port → V) (z : V → Bool) :
    outlet g (a ∘ numberPorts) z = boundary g z + ∑ p, (z (a p)).toNat := by
  rw [outlet, ← Equiv.sum_comp numberPorts (fun p => (z (a p)).toNat)]
  refine congrArg (· + _) (sum_congr rfl fun e _ => ?_)
  simp [jump, ite_not]

theorem two_links {g : E → V × V} {a : Port → V}
    (hg : RegularShore g (a ∘ numberPorts)) (z : V → Bool) (hz : PathSubtour.Nonconstant z)
    (hd : boundary g z ≤ 2) :
    boundary g z = 2 ∧ (∑ p, (z (a p)).toNat) = 2 := by
  obtain ⟨v, w, hvw⟩ := hz
  have he (b : Bool) : ∃ u, z u = b := by
    by_contra! h
    have hv := h v
    have hw := h w
    cases b <;> simp_all
  have ht := he true
  have hf : ∃ v, (!z v) = true := by simpa using he false
  have hx := hg.cut z ht
  have hy := hg.cut (fun v => !z v) hf
  rw [outlet_ports] at hx hy
  have hbd : boundary g (fun v => !z v) = boundary g z := by
    refine sum_congr rfl fun e _ => ?_
    simp [jump]
  rw [hbd] at hy
  have hsum : (∑ p, (z (a p)).toNat) + (∑ p, (!z (a p)).toNat) = 4 := by
    rw [← sum_add_distrib]
    have h : ∀ b : Bool, b.toNat + (!b).toNat = 1 := by decide
    simp_rw [h, sum_const, card_univ]
    rfl
  omega

#print axioms two_links

end RailBridge.TwoPort

/-!
# Port endpoints on rigid and singleton shores

On a shore with two or more vertices, a common port endpoint gives a cut of size at most two.
A regular shore with one vertex has no edges and gives the four-port and flexible properties.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw
variable {V E : Type} [Fintype E] {g : E → V × V} {a : Port → V}

/-- Each port has a different endpoint if the shore has two or more vertices. -/
theorem distinct_ends [Nontrivial V] (hg : RegularShore g (a ∘ numberPorts))
    (hm : ∀ z, PathSubtour.Nonconstant z → 3 ≤ boundary g z) : Function.Injective a := by
  classical
  intro p q hpq
  by_contra hne
  let z : V → Bool := fun u => decide (u = a p)
  obtain ⟨w, hw⟩ := exists_ne (a p)
  have hbd : 3 ≤ boundary g z := hm z ⟨a p, w, by simp [z, hw]⟩
  have hout : boundary g z + ∑ r, (z (a r)).toNat = 4 := by
    rw [← outlet_ports]
    exact hg.single (a p) z (fun u => by simp [z])
  have hports : 2 ≤ ∑ r, (z (a r)).toNat := by
    have hsub : ∑ r ∈ ({p, q} : Finset Port), (z (a r)).toNat ≤ ∑ r, (z (a r)).toNat :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair hne] at hsub
    simpa [z, hpq] using hsub
  omega

/-- A regular shore with one vertex gives the four-port and flexible properties. -/
theorem singleton_rules [Subsingleton V] [DecidableEq E]
    (hg : RegularShore g (a ∘ numberPorts)) : FourPort g a univ ∧ Flexible g a univ := by
  haveI : IsEmpty E := ⟨fun e => hg.loopless e (Subsingleton.elim _ _)⟩
  let b : Bool → V := fun _ => a (false, false)
  have ha : a = fun p => b p.1 := funext fun _ => Subsingleton.elim _ _
  have hp : Piece g b univ := by
    refine ⟨fun _ => by simp, fun _ _ => ⟨fun _ => ∅, fun _ => ∅, fun t => ?_, by simp⟩⟩
    refine ⟨fun f _ i j => congrArg f (Subsingleton.elim i j),
      fun f _ i j => congrArg f (Subsingleton.elim i j), fun f => ?_⟩
    cases t <;> simp [b, CharTwo.add_self_eq_zero]
  rw [ha]
  exact ⟨hp.four_port, hp.flexible⟩

#print axioms distinct_ends
#print axioms singleton_rules

end RailBridge.TwoPort
