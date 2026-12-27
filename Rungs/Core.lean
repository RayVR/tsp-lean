import CycleMatching
import ThirdConnection
import ManyPairs.ParityRates

/-!
# A cubic core with a perfect matching

Use two as the lower cut bound. At a pair of vertices
the stronger bound just rules out parallel edges.
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {M : Finset E} {t : E → 𝔽}

structure Core (g : E → V × V) : Prop where
  loopless : ∀ e, (g e).1 ≠ (g e).2
  regular : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 3 * ∑ v, q v
  cuts : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2 ≤ boundary g f
  pair : ∀ U : Finset V, U.card = 2 → 3 ≤ boundary g (fun v => decide (v ∈ U))

def Perfect (g : E → V × V) (M : Finset E) : Prop :=
  ∀ u, ∃! e, e ∈ M ∧ ((g e).1 = u ∨ (g e).2 = u)

omit [DecidableEq E] in
theorem Core.even (h : Core g) : Even (Fintype.card V) := by
  have ht := h.regular (fun _ => 1)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at ht
  have hm : Even (3 * Fintype.card V) := ⟨Fintype.card E,by omega⟩
  exact (Nat.even_mul.mp hm).resolve_left (by decide)

theorem Core.matching (h : Core g) (w : E → ℝ) :
    ∃ M : Finset E, Perfect g M ∧ 3 * (∑ e ∈ M, w e) ≤ ∑ e, w e := by
  have ho := CyclePorts.odd_width g (k := 3) (by decide) h.even h.regular h.cuts
  have ht := CyclePorts.odd_cut_point g (by decide : 0 < 3) h.loopless h.regular ho
  obtain ⟨J,_,_,F,hf,hw⟩ := ht.label_cover g (by decide) h.loopless h.regular
  obtain ⟨j,hj⟩ := CyclePorts.cheap_of_uniform F hw w
  exact ⟨F j,hf j,by simpa using hj⟩

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem Perfect.sum (hm : Perfect g M) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Type} [AddCommMonoid A] (f : V → A) :
    (∑ e : ↥M, (f (g e).1 + f (g e).2)) = ∑ v, f v := by
  let p (s : ↥M × Bool) := if s.2 then (g s.1).1 else (g s.1).2
  have hp (s : ↥M × Bool) : s.1.val ∈ M ∧ ((g s.1).1 = p s ∨ (g s.1).2 = p s) :=
    ⟨s.1.property,by unfold p; split <;> simp⟩
  have hb : Function.Bijective p := by
    constructor
    · rintro ⟨e,b⟩ ⟨d,c⟩ h
      have hs : e = d := Subtype.ext ((hm _).unique (hp (e,b)) (h.symm ▸ hp (d,c)))
      subst d
      cases b <;> cases c <;> simp [p,hl,(hl e).symm] at h ⊢
    intro v
    obtain ⟨e,⟨he,he'⟩,_⟩ := hm v
    rcases he' with h|h
    · exact ⟨(⟨e,he⟩,true),h⟩
    exact ⟨(⟨e,he⟩,false),h⟩
  have := Equiv.sum_comp (Equiv.ofBijective p hb) f
  rw [Fintype.sum_prod_type] at this
  simpa [Fintype.sum_bool,Equiv.ofBijective_apply,p] using this

omit [DecidableEq E] in
theorem Perfect.size (hm : Perfect g M) (hg : Core g) : 2 * M.card = Fintype.card V := by
  simpa [mul_comm] using hm.sum hg.loopless (fun _ => (1 : ℕ))

theorem Perfect.cycles (hm : Perfect g M) (hg : Core g) (q : V → ℕ) :
    (∑ e : ↥(Mᶜ), (q (g e).1 + q (g e).2)) = 2 * ∑ v, q v := by
  have h := sum_add_sum_compl M (fun e => q (g e).1 + q (g e).2)
  rw [← sum_coe_sort M,← sum_coe_sort Mᶜ,hm.sum hg.loopless q,hg.regular] at h
  omega

theorem Perfect.cycle_parity (hm : Perfect g M) (hg : Core g) (q : V → 𝔽) :
    (∑ e : ↥(Mᶜ), (q (g e).1 + q (g e).2)) = 0 := by
  have h := congrArg (Nat.cast (R := 𝔽)) (hm.cycles hg (fun v => (q v).val))
  simpa [ZMod.natCast_zmod_val,show (2 : 𝔽) = 0 by decide] using h

#print axioms Core.matching
#print axioms Perfect.sum
#print axioms Perfect.cycle_parity

end
end RailBridge.Rungs
