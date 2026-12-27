import SixBlocks.Pinch
import CycleMixtures.Levels

/-!
# Equal frequencies on the links

Use each binary cycle and its complement. At minimum cut six, a set
of at most five links misses a given color with probability two to
the negative of its size.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired CycleMixture

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

def ink (x : ↥(allCycles g)) (e : E) := decide (x.val e = 1)

omit [Fintype V] [DecidableEq V] in
theorem ink_even (he : EvenState g univ) (x : ↥(allCycles g)) (b : Bool) :
    EvenState g (color (ink x) b) := (mem_cycle.mp x.property).even he b

omit [Fintype V] [DecidableEq V] in
theorem ink_mean (he : EvenState g univ) (b : Bool) (f : Finset E → ℝ) :
    ∑ x : ↥(allCycles g), f (color (ink x) b) =
      ((allCycles g).card : ℝ) * ∑ S, cycleWeight g S * f S := by
  have ht (x : ↥(allCycles g)) : color (ink x) true = selected x.val := by
    ext e
    simp [color,ink,selected]
    exact (by decide : ∀ z : ZMod 2, z = 1 ↔ z ≠ 0) _
  have hf (x : ↥(allCycles g)) : color (ink x) false = univ \ selected x.val := by
    rw [← ht]
    ext
    simp [color]
  have hs (F : Finset E → ℝ) : ∑ x : ↥(allCycles g), F (selected x.val) =
      ((allCycles g).card : ℝ) * ∑ S, cycleWeight g S * F S := by
    have hn : ((allCycles g).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_allCycles_pos g)).ne'
    rw [sum_coe_sort (allCycles g) (fun x => F (selected x)),sum_cycleWeight_mul,
      mul_div_cancel₀ _ hn]
  cases b
  · simp_rw [hf]
    rw [hs (fun S => f (univ \ S)),opposite_mass he f]
  simp_rw [ht]
  exact hs f

omit [DecidableEq E] in
theorem six_border (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (S : Finset V) (hn : S.Nonempty) (hp : S ≠ univ) : 6 ≤ (border g S).card := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
    by_contra! h
    exact hp (eq_univ_of_forall h)
  rw [card_border_boundary]
  exact h6 _ ⟨u,v,by simp [hu,hv]⟩

theorem six_after_five (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (D : Finset E) (hd : D.card ≤ 5) : Joins g (univ \ D) univ := by
  rw [joins_iff_cut]
  intro S hn hp h
  rw [across_full] at h
  have hm : border g S ⊆ D := by
    intro e he
    exact Classical.byContradiction fun hh =>
      disjoint_left.mp h (mem_sdiff.mpr ⟨mem_univ _,hh⟩) he
  have := (six_border h6 S hn hp.ne).trans (card_le_card hm)
  omega

theorem six_join (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f) :
    Joins g univ univ := by
  simpa using six_after_five h6 ∅ (by simp)

variable [Nonempty V]

theorem ink_pattern (he : EvenState g univ)
    (h6 : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary g f)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    {D : Finset E} (hd : D.card ≤ 5) (b : Bool) :
    2 ^ D.card * (univ.filter fun x : ↥(allCycles g) => ∀ e ∈ D, ink x e ≠ b).card =
      (allCycles g).card := by
  let f (S : Finset E) : ℝ := if S ∩ D = ∅ then 1 else 0
  have hm : ∑ S, cycleWeight g S * f S = 1 / 2 ^ D.card := by
    have h := mass_free_pattern (cycle_law (six_join h6))
      (six_after_five h6 D hd) (fun e _ => hl e) (empty_subset D)
    rw [← h,Uniform.mass]
    refine sum_congr rfl fun S _ => ?_
    by_cases hx : S ∩ D = ∅ <;> simp [f,hx]
  have hc (x : ↥(allCycles g)) : color (ink x) b ∩ D = ∅ ↔ ∀ e ∈ D, ink x e ≠ b := by
    rw [← disjoint_iff_inter_eq_empty,disjoint_comm,disjoint_left]
    simp [color]
  have h := ink_mean he b f
  rw [hm] at h
  simp only [f,hc] at h
  rw [card_filter]
  have hh := congrArg (fun t : ℝ => 2 ^ D.card * t) h
  dsimp only at hh
  rw [← mul_div_assoc, mul_one, mul_div_cancel₀ _ (by positivity)] at hh
  exact_mod_cast hh

#print axioms ink_pattern

end
end RailBridge.SixBlock
