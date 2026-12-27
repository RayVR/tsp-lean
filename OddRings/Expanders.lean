import OddRings.Intervals
import OddRings.Balance
import OddRings.Routes

/-!
# A balanced cut with a repeated exit on bipartite expanders

Replace three edges with no common city. Each nontrivial cut retains
at least six edges. The expansion parameter increases by at most twelve.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank Layers

variable {V E : Type} [Fintype V] [Fintype E] {g : E ⊕ Fin 3 → V × V}

omit [Fintype V] in
theorem retained (g : E ⊕ Fin 3 → V × V) (f : V ⊕ Town → Bool) :
    boundary g (f ∘ Sum.inl) ≤ boundary (ring g) f := by
  obtain ⟨r,hr⟩ := passage (s := fun _ => shortPin) (fun _ => ⟨0,1,by change shortPin 0 ≠ shortPin 1; decide⟩)
  exact hr.boundary_le g f

omit [Fintype V] in
theorem four (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) :
    ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (ring g) f :=
  substitution_four hc (retained g) (fun y _ h => road_four y h)

theorem six [DecidableEq V] (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (h6 : SixCuts g) (hs : spread g) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    SixCuts (ring g) := by
  refine substitution_six h6 hs hl hc (retained g) (fun y _ h => road_six y h) ?_
  intro y b hy
  refine ⟨road_three _ (single_split ?_ hy),(pins_le y b).trans hy.le⟩
  simp [Town,Site]

theorem regular (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ x, q x) :
    ∀ q : V ⊕ Town → ℕ, (∑ e, (q (ring g e).1 + q (ring g e).2)) = 4 * ∑ x, q x := by
  let p (_ : Fin 3) := Sum.elim (fun _ : E => false) shortPin
  have hm (j) : PathSubtour.Nonconstant (ports p j) := ⟨0,1,by change shortPin 0 ≠ shortPin 1; decide⟩
  obtain ⟨r,h⟩ := passage hm
  exact h.regular hr

theorem expansion [DecidableEq V] {K : ℕ} (hx : Expands g K)
    (h₄ : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (ring g) f)
    (h₆ : SixCuts (ring g)) : Expands (ring g) (K+12) := by
  intro f
  by_cases hf : PathSubtour.Nonconstant f
  · have h₄' := h₄ f hf
    by_cases hs : ∀ b, 2 ≤ minority f b
    · have h₆' := (six_iff _).mp h₆ f hs
      obtain ⟨b,hb⟩ := hx (f ∘ Sum.inl)
      have he := hb.trans (Nat.mul_le_mul_left _ (retained g f))
      have h : minority (f ∘ Sum.inr) b ≤ 72 := by
        rw [minority_card]
        simpa [Town,Site] using card_le_univ (univ.filter fun x : Town => f (.inr x) ≠ b)
      refine ⟨b,?_⟩
      rw [Fintype.sum_sum_type,add_mul]
      simp only [minority,Function.comp_apply] at h he
      omega
    push_neg at hs
    obtain ⟨b,hb⟩ := hs
    refine ⟨b,?_⟩
    rw [add_mul]
    unfold minority at hb
    omega
  let b := f (.inr (0,0))
  have hu (x) : f x = b := Classical.byContradiction fun hne => hf ⟨x,.inr (0,0),hne⟩
  exact ⟨b,by simp [jump,hu]⟩

#print axioms six
#print axioms expansion

variable [DecidableEq V] [DecidableEq E]

theorem no_rainbow {k : Wire E → Fin 4} {x : V ⊕ Town → Bool}
    (hz : ∀ e, x (ring g e).1 ≠ x (ring g e).2) (hp : Proper (ring g) k) :
    ∃ S : Finset (V ⊕ Town),
      (S.filter fun v => x v = false).card = (S.filter fun v => x v = true).card ∧
      (border (ring g) S).card = 6 ∧ (Ten.ports (ring g) x S false).card = 3 ∧
      ∃ d, 2 ≤ (edges k d ∩ Ten.ports (ring g) x S false).card ∧
        ((univ.filter fun e => k e ≠ d) ∩ border (ring g) S).card ≤ 2 := by
  obtain ⟨S,hS,hs,d,hd⟩ := color_obstruction g hp
  obtain ⟨ha,hb,hc⟩ := repeated_exit hz hp hS hs hd
  have := other_three k (border (ring g) S) d
  exact ⟨S,ha,hs,hb,d,hc,by omega⟩

/-- Even the minimum cut requirement alone can fail in a cubic complement.
The selected edges need no particular colors. -/
theorem obstruction {K : ℕ}
    (hi : Function.Injective (fun e => s((g e).1,(g e).2)))
    (z : V → Bool) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hp : ∀ i, z (g (.inr i)).1 = false) (hs : spread g)
    (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ x, q x)
    (hc : ∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f)
    (h6 : SixCuts g) (he : Expands g K) :
    Function.Injective (fun e => s((ring g e).1,(ring g e).2)) ∧
    (∀ e, Sum.elim z layer (ring g e).1 ≠ Sum.elim z layer (ring g e).2) ∧
    (∀ q : V ⊕ Town → ℕ, (∑ e, (q (ring g e).1 + q (ring g e).2)) = 4 * ∑ x, q x) ∧
    (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary (ring g) f) ∧
    SixCuts (ring g) ∧ Expands (ring g) (K+12) ∧
    ∀ k, Proper (ring g) k → ∃ S : Finset (V ⊕ Town),
      (S.filter fun v => Sum.elim z layer v = false).card =
        (S.filter fun v => Sum.elim z layer v = true).card ∧
      (border (ring g) S).card = 6 ∧ (Ten.ports (ring g) (Sum.elim z layer) S false).card = 3 ∧
      ∃ d, 2 ≤ (edges k d ∩ Ten.ports (ring g) (Sum.elim z layer) S false).card ∧
        ((univ.filter fun e => k e ≠ d) ∩ border (ring g) S).card ≤ 2 := by
  have h₆ := six hc h6 hs (fun e h => hz e (congrArg z h))
  have h₄ := four hc
  have hb := bipartite z hz hp
  exact ⟨simple hi,hb,regular hr,h₄,h₆,expansion he h₄ h₆,fun _ => no_rainbow hb⟩

#print axioms no_rainbow
#print axioms obstruction

end
end RailBridge.OddRing
