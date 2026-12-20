import CapTest
import LinkInduction

/-!
# Total edge parity on a regular shore

On a regular shore, the sum of all internal edge incidences in `ZMod 2` is equal to the sum of the
four port incidences.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type} [Fintype V] [Fintype E]
    {g : E → V × V} {a : Port → V}

/-- The sum of all internal edge incidences is equal to the sum of the port incidences in `ZMod 2`. -/
theorem regular_total (hg : RegularShore g (a ∘ numberPorts)) (f : V → ZMod 2) :
    (∑ e, (f (g e).1 + f (g e).2)) = ∑ p, f (a p) := by
  classical
  let val : Option V → ℕ
    | some v => (f v).val
    | none => 0
  have h := congrArg (Nat.cast (R := ZMod 2)) (hg.close_properties.2.1 val)
  rw [Fintype.sum_sum_type] at h
  simp only [close, val, Function.comp_apply, add_zero, Nat.cast_add, Nat.cast_sum,
    Nat.cast_mul, ZMod.natCast_zmod_val] at h
  have hfour : ((4 : ℕ) : ZMod 2) = 0 := by decide
  rw [hfour, zero_mul, Equiv.sum_comp numberPorts (fun p => f (a p))] at h
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

#print axioms regular_total

end RailBridge.TwoPort

/-!
# Cut at one vertex

A vertex of degree 4 gives a cut of 4 edges.
The port bijection puts the selected edge at the first port.
The shore with value `true` has one vertex.
The other shore has one less vertex than the graph.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {g : E → V × V}

theorem prepare_edge
    (hs : ∀ v f, (∀ u, f u = true ↔ u = v) → boundary g f = 4)
    (e : E) (hl : (g e).1 ≠ (g e).2) :
    ∃ (z : V → Bool) (d : Port ≃ Links g z), (d (false,false)).val = e ∧
      Subsingleton (Side z true) ∧ Fintype.card (Side z false) < Fintype.card V := by
  let z : V → Bool := fun v => decide (v = (g e).2)
  have hbd : boundary g z = Fintype.card Port := by
    rw [hs (g e).2 z (fun u => by simp [z])]
    rfl
  obtain ⟨d₀⟩ := enumerate_edges (g := g) (z := z) (D := Port) hbd
  let e' : Links g z := ⟨e, by simp [z, hl]⟩
  refine ⟨z, (Equiv.swap (false, false) (d₀.symm e')).trans d₀, ?_, ?_, ?_⟩
  · simp [e']
  · exact ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => Subtype.ext (by simp [z] at hu hv; exact hu.trans hv.symm)⟩
  · exact smaller_side ⟨(g e).1, (g e).2, e'.property⟩ false

#print axioms prepare_edge

end RailBridge.TwoPort

/-!
# Price allowance for a specified edge

Select the singleton cut at one endpoint.
Keep the specified edge at the first port and add a triangle to the other shore.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

theorem marked_price (ht : TriangleRule (Fintype.card V))
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v f, (∀ u, f u = true ↔ u = v) → boundary g f = 4)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) (e : E) :
    EvenState g univ ∧ ∀ w : E → ℝ, (∀ i, 0 ≤ w i) →
      ∃ s H : Finset E, EvenState g s ∧ Connected g (s ∪ H) ∧ Connected g (sᶜ ∪ H) ∧
        6 * (∑ i ∈ H, w i) + w e ≤ ∑ i, w i := by
  obtain ⟨z, d, hd, hsing, hn⟩ := prepare_edge hs e (hl e)
  obtain ⟨u, ul, ur⟩ := vertex_order z
  have he := junction_order d u ul ur
  obtain ⟨h₁, h₂, h₃⟩ := he.symm.closed hl hs hc
  obtain ⟨hL, hR⟩ := junction_children h₁ h₂ h₃
  haveI : IsEmpty (Inside g z true) := ⟨fun i => hR.loopless i (Subsingleton.elim _ _)⟩
  have hcap := ht _ _ hn hL
  refine ⟨he.even (junction_even (regular_total hL) (regular_total hR)), fun w hw => ?_⟩
  obtain ⟨s, H, hp, hr, hb, hcost⟩ := cap_test (h := induced g z true)
    (b := outerEnds d true) hcap (w ∘ edgeEquiv d) (fun _ => hw _)
  have hresp := he.response (c := fun _ => .inr (outerEnds d true (false, false)))
    (t := true) (S := s) (H := H) ⟨hr, hb, hp⟩
  refine ⟨_, _, hresp.parity, hresp.red, hresp.blue, ?_⟩
  rw [Finset.sum_map, ← Equiv.sum_comp (edgeEquiv d) w, ← hd]
  exact hcost

#print axioms marked_price

end RailBridge.TwoPort
