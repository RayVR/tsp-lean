import ShoreRoot
import RegularGraphPoint

/-!
# Regular shores

Each vertex has four incidences. Each nonempty subset has a minimum of four cut edges.
The count includes the edges to the root.
-/

namespace CutParityLaw

open Finset RailBridge FractionalCuts

noncomputable section

variable {V E : Type} [Fintype E]

/-- The number of internal and exterior incidences on a Boolean shore. -/
def outlet (g : E → V × V) (a : Fin 4 → V) (f : V → Bool) : ℕ :=
  crossing g (fun _ => 1) f + ∑ j, (f (a j)).toNat

/-- A shore which becomes four-regular and four-edge-connected after closure. -/
structure RegularShore (g : E → V × V) (a : Fin 4 → V) : Prop where
  loopless : ∀ e, (g e).1 ≠ (g e).2
  single : ∀ (v : V) (f : V → Bool),
    (∀ u, f u = true ↔ u = v) → outlet g a f = 4
  cut : ∀ f : V → Bool, (∃ v, f v = true) → 4 ≤ outlet g a f

/-- The shore with one vertex and no internal edges is regular. -/
theorem regular_singleton :
    RegularShore (fun e : Empty => e.elim : Empty → Unit × Unit) (fun _ => ()) := by
  refine ⟨fun e => e.elim,?_,?_⟩
  · intro v f hf
    have htrue : f () = true := (hf ()).2 (Subsingleton.elim _ _)
    simp [outlet,crossing,htrue]
  · intro f hf
    obtain ⟨v,hv⟩ := hf
    simp [outlet,crossing,Subsingleton.elim v (),hv]

private theorem boundary_close (g : E → V × V) (a : Fin 4 → V)
    (z : Option V → Bool) :
    boundary (close g a) z = outlet g a (fun v => z (some v) ^^ z none) := by
  rw [boundary,Fintype.sum_sum_type]
  change (∑ e, jump (z (some (g e).1)) (z (some (g e).2))) +
    ∑ j, jump (z (some (a j))) (z none) = _
  unfold outlet crossing
  congr 1
  · apply sum_congr rfl
    intro e _
    have hx (x y b : Bool) :
        jump x y = (if (x ^^ b) ≠ (y ^^ b) then 1 else 0) := by
      cases x <;> cases y <;> cases b <;> decide
    exact hx _ _ _
  · apply sum_congr rfl
    intro j _
    have hx (x b : Bool) : jump x b = (x ^^ b).toNat := by
      cases x <;> cases b <;> decide
    exact hx _ _

private theorem xor_eq_of_not_true (x y : Bool) (h : (x ^^ y) ≠ true) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem exists_true_xor {V : Type} (z : Option V → Bool)
    (hz : PathSubtour.Nonconstant z) : ∃ v, (z (some v) ^^ z none) = true := by
  obtain ⟨u,v,huv⟩ := hz
  by_contra hn
  push_neg at hn
  have hs (w : Option V) : z w = z none := by
    cases w with
    | none => rfl
    | some w =>
        exact xor_eq_of_not_true _ _ (hn w)
  exact huv ((hs u).trans (hs v).symm)

private theorem sum_fiber {A W : Type} [Fintype A] [Fintype W] [DecidableEq W]
    (q : A → W) (f : W → ℕ) :
    (∑ a, f (q a)) = ∑ w, (∑ a, if q a = w then 1 else 0) * f w := by
  symm
  calc
    (∑ w, (∑ a, if q a = w then 1 else 0) * f w) =
        ∑ w, ∑ a, (if q a = w then 1 else 0) * f w := by
      apply sum_congr rfl
      intro w _
      rw [sum_mul]
    _ = ∑ a, ∑ w, (if q a = w then 1 else 0) * f w := sum_comm
    _ = ∑ a, f (q a) := by simp

/-- The root and a regular shore give a loopless four-regular graph with minimum cut four. -/
theorem RegularShore.close_properties [Fintype V] [DecidableEq V]
    {g : E → V × V} {a : Fin 4 → V} (h : RegularShore g a) :
    (∀ e, (close g a e).1 ≠ (close g a e).2) ∧
    (∀ f : Option V → ℕ,
      (∑ e, (f (close g a e).1 + f (close g a e).2)) = 4 * ∑ v, f v) ∧
    (∀ f : Option V → Bool, PathSubtour.Nonconstant f → 4 ≤ boundary (close g a) f) := by
  constructor
  · intro e
    cases e with
    | inl e =>
        intro heq
        apply h.loopless e
        exact Option.some.inj heq
    | inr j => simp [close]
  constructor
  · intro f
    rw [Fintype.sum_sum_type,Fintype.sum_option,mul_add]
    have hv (v : V) :
        (∑ e, ((if (g e).1 = v then 1 else 0) +
          (if (g e).2 = v then 1 else 0))) +
          ∑ j, (if a j = v then 1 else 0) = 4 := by
      let q : V → Bool := fun u => decide (u = v)
      have hs := h.single v q (fun u => by simp [q])
      calc
        (∑ e, ((if (g e).1 = v then 1 else 0) +
            (if (g e).2 = v then 1 else 0))) +
            ∑ j, (if a j = v then 1 else 0) = outlet g a q := by
          unfold outlet crossing
          congr 1
          · apply sum_congr rfl
            intro e _
            have hne := h.loopless e
            by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;>
              simp [q,h₁,h₂]
            exact (hne (h₁.trans h₂.symm)).elim
          · apply sum_congr rfl
            intro j _
            by_cases hj : a j = v <;> simp [q,hj]
        _ = 4 := hs
    calc
      (∑ e : E, (f (some (g e).1) + f (some (g e).2))) +
          ∑ j : Fin 4, (f (some (a j)) + f none) =
          ∑ v : V, 4 * f (some v) + 4 * f none := by
        let q : (E ⊕ E) ⊕ Fin 4 → V
          | .inl (.inl e) => (g e).1
          | .inl (.inr e) => (g e).2
          | .inr j => a j
        have hcount (v : V) : (∑ s, if q s = v then 1 else 0) = 4 := by
          rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
          dsimp only [q]
          rw [← sum_add_distrib]
          exact hv v
        have hq := sum_fiber q (fun v => f (some v))
        simp_rw [hcount] at hq
        rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hq
        dsimp only [q] at hq
        rw [sum_add_distrib,sum_add_distrib]
        simp only [sum_const,card_fin,nsmul_eq_mul]
        omega
      _ = 4 * f none + 4 * ∑ v : V, f (some v) := by
        rw [mul_sum]
        omega
  · intro f hf
    rw [boundary_close]
    exact h.cut _ (exists_true_xor f hf)

/-- The uniform edge table of the closed shore is subtour feasible. -/
theorem RegularShore.close_feasible [Fintype V] [DecidableEq V]
    {g : E → V × V} {a : Fin 4 → V} (h : RegularShore g a) :
    SubtourFeasible (graphPoint 4 (close g a)) := by
  obtain ⟨hl,hr,hc⟩ := h.close_properties
  exact graphPoint_feasible 4 (by omega) (close g a) hl hr hc

#print axioms regular_singleton
#print axioms RegularShore.close_feasible

end
end CutParityLaw
