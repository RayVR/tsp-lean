import LinkInduction

/-!
# No repair allowance on a specified minimum cut

Cut a four-regular graph into two regular shores.
The two price inequalities on the smaller shores give the price test on the full graph.
The repair allowance excludes the price of the cut.
-/

namespace RailBridge.TwoPort
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {g : E → V × V}

/-- Each minimum cut can keep its full repair allowance. -/
theorem cut_price (hb : UnsplitRules (Fintype.card V))
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : ∀ v f, (∀ u, f u = true ↔ u = v) → boundary g f = 4)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    {z : V → Bool} (hz : boundary g z = 4) :
    EvenState g univ ∧
      ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ s H : Finset E, EvenState g s ∧ Connected g (s ∪ H) ∧ Connected g (sᶜ ∪ H) ∧
        6 * (∑ e ∈ H, w e) + (∑ e, if z (g e).1 ≠ z (g e).2 then w e else 0) ≤
          ∑ e, w e := by
  obtain ⟨d⟩ := enumerate_edges (g := g) (z := z) (D := Port) (hz.trans (by decide))
  obtain ⟨u, ul, ur⟩ := vertex_order z
  have he := junction_order d u ul ur
  obtain ⟨h₁, h₂, h₃⟩ := he.symm.closed hl hs hc
  obtain ⟨hl', hr'⟩ := junction_children h₁ h₂ h₃
  have hne : PathSubtour.Nonconstant z := by
    by_contra h
    have heq : ∀ v w, z v = z w := fun v w => by
      by_contra hv
      exact h ⟨v, w, hv⟩
    have hzero : boundary g z = 0 :=
      sum_eq_zero fun e _ => by simp [jump, heq (g e).1 (g e).2]
    omega
  have hL := (regular_rules hb hl' (smaller_side hne false)).1
  have hR := (regular_rules hb hr' (smaller_side hne true)).1
  refine ⟨he.even (junction_even hL.total hR.total), fun w hw => ?_⟩
  obtain ⟨s, H, hp, hr, hb', _, hw'⟩ :=
    junction_price hL hR (w ∘ edgeEquiv d) (fun e => hw _)
  have hr' := he.response (c := fun _ => .inl (outerEnds d false (false, false)))
    (t := true) (S := s) (H := H) ⟨hr, hb', hp⟩
  refine ⟨_, _, hr'.parity, hr'.red, hr'.blue, ?_⟩
  rw [Finset.sum_map]
  simp only [Function.comp_apply] at hw'
  exact (add_le_add hw' le_rfl).trans_eq (interior_price d w)

#print axioms cut_price

end RailBridge.TwoPort
