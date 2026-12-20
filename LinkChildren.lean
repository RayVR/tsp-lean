import LinkCut
import PortJunction

/-!
# The two sides of a two-edge cut

If a regular shore has a two-edge cut, each side is a regular shore.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V W E F : Type} [Fintype E] [Fintype F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}

private theorem outlet_left (f : V → Bool) :
    outlet (link g a h b) (rim a b ∘ numberPorts) (Sum.elim f (fun _ => false)) =
      outlet g (a ∘ numberPorts) f := by
  rw [outlet_ports, outlet_ports]
  unfold boundary
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [link, Sum.elim_inl, Sum.elim_inr]
  have hfalse : ∀ x : Bool, jump x false = x.toNat := by decide
  have hzero : (∑ _ : F, jump false false) = 0 := by simp [jump]
  rw [hzero, zero_add]
  simp_rw [hfalse, Fintype.sum_prod_type, Fintype.sum_bool, rim, Sum.elim_inl, Sum.elim_inr]
  simp only [Bool.toNat_false, add_zero, zero_add]
  omega

private theorem outlet_right (f : W → Bool) :
    outlet (link g a h b) (rim a b ∘ numberPorts) (Sum.elim (fun _ => false) f) =
      outlet h (b ∘ numberPorts) f := by
  rw [outlet_ports, outlet_ports]
  unfold boundary
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [link, Sum.elim_inl, Sum.elim_inr]
  have hfalse : ∀ x : Bool, jump false x = x.toNat := by decide
  have hzero : (∑ _ : E, jump false false) = 0 := by simp [jump]
  rw [hzero, zero_add]
  simp_rw [hfalse, Fintype.sum_prod_type, Fintype.sum_bool, rim, Sum.elim_inl, Sum.elim_inr]
  simp only [Bool.toNat_false, add_zero, zero_add]
  omega

/-- Each side of a two-edge cut in a regular shore is a regular shore. -/
theorem regular_children
    (hg : RegularShore (link g a h b) (rim a b ∘ numberPorts)) :
    RegularShore g (a ∘ numberPorts) ∧ RegularShore h (b ∘ numberPorts) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro e he
    exact hg.loopless (.inl e) (congrArg Sum.inl he)
  · intro v f hf
    rw [← outlet_left (h := h) (b := b)]
    exact hg.single (.inl v) (Sum.elim f (fun _ => false)) (by rintro (u | u) <;> simp [hf])
  · rintro f ⟨v, hv⟩
    rw [← outlet_left (h := h) (b := b)]
    exact hg.cut (Sum.elim f (fun _ => false)) ⟨.inl v, hv⟩
  · intro e he
    exact hg.loopless (.inr (.inl e)) (congrArg Sum.inr he)
  · intro w f hf
    rw [← outlet_right (g := g) (a := a)]
    exact hg.single (.inr w) (Sum.elim (fun _ => false) f) (by rintro (u | u) <;> simp [hf])
  · rintro f ⟨w, hw⟩
    rw [← outlet_right (g := g) (a := a)]
    exact hg.cut (Sum.elim (fun _ => false) f) ⟨.inr w, hw⟩

#print axioms regular_children

end RailBridge.TwoPort

/-!
# The two sides of a junction

If a junction has no loops, degree four, and minimum cut four, each side is a regular shore.
-/

namespace RailBridge.TwoPort
open Finset CutParityLaw

variable {V W E F : Type} [Fintype E] [Fintype F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}

private theorem boundary_left (f : V → Bool) :
    boundary (junction g a h b) (Sum.elim f (fun _ => false)) =
      outlet g (a ∘ numberPorts) f := by
  rw [outlet_ports]
  unfold boundary
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [junction, Sum.elim_inl, Sum.elim_inr]
  have hfalse : ∀ x : Bool, jump x false = x.toNat := by decide
  have hzero : (∑ _ : F, jump false false) = 0 := by simp [jump]
  rw [hzero, zero_add]
  simp_rw [hfalse]

private theorem boundary_right (f : W → Bool) :
    boundary (junction g a h b) (Sum.elim (fun _ => false) f) =
      outlet h (b ∘ numberPorts) f := by
  rw [outlet_ports]
  unfold boundary
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [junction, Sum.elim_inl, Sum.elim_inr]
  have hfalse : ∀ x : Bool, jump false x = x.toNat := by decide
  have hzero : (∑ _ : E, jump false false) = 0 := by simp [jump]
  rw [hzero, zero_add]
  simp_rw [hfalse]

/-- Each side of a junction with no loops, degree four, and minimum cut four is a regular shore. -/
theorem junction_children
    (hloop : ∀ e, (junction g a h b e).1 ≠ (junction g a h b e).2)
    (hs : ∀ v f, (∀ u, f u = true ↔ u = v) → boundary (junction g a h b) f = 4)
    (hcut : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (junction g a h b) f) :
    RegularShore g (a ∘ numberPorts) ∧ RegularShore h (b ∘ numberPorts) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro e he
    exact hloop (.inl e) (congrArg Sum.inl he)
  · intro v f hf
    rw [← boundary_left (h := h) (b := b)]
    exact hs (.inl v) (Sum.elim f (fun _ => false)) (by rintro (u | u) <;> simp [hf])
  · rintro f ⟨v, hv⟩
    rw [← boundary_left (h := h) (b := b)]
    exact hcut (Sum.elim f (fun _ => false))
      ⟨.inl v, .inr (b (false, false)), by simp [hv]⟩
  · intro e he
    exact hloop (.inr (.inl e)) (congrArg Sum.inr he)
  · intro w f hf
    rw [← boundary_right (g := g) (a := a)]
    exact hs (.inr w) (Sum.elim (fun _ => false) f) (by rintro (u | u) <;> simp [hf])
  · rintro f ⟨w, hw⟩
    rw [← boundary_right (g := g) (a := a)]
    exact hcut (Sum.elim (fun _ => false) f)
      ⟨.inr w, .inl (a (false, false)), by simp [hw]⟩

#print axioms junction_children

end RailBridge.TwoPort
