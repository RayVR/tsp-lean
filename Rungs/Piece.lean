import Rungs.Offer
import Rungs.Cut

/-!
# Quartic pieces and repeated joins
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V W E F H K : Type} [Fintype E] [Fintype F] [Fintype H] [Fintype K]
variable [Fintype V] [Fintype W] {g : E → V × V} {l : F → W × W}
    {a : Option H → Pin → V} {b : Option K → Pin → W}
    {n : E → ℕ} {m : F → ℕ} {A : H → Pin → V}

/-- A quartic graph with four pins at each opening. Each price bound is in sixths. -/
structure Piece (g : E → V × V) (n : E → ℕ) (a : H → Pin → V) : Prop where
  rule : Flexible g n a
  cap : ∀ e, n e ≤ 4
  loops : ∀ e, (g e).1 ≠ (g e).2
  separate : ∀ i x y, a i (false,x) ≠ a i (true,y)
  degrees : ∀ f : V → ℕ, (∑ e, (f (g e).1 + f (g e).2)) +
    (∑ i, ∑ p, f (a i p)) = 4 * ∑ v, f v

theorem Core.piece [DecidableEq V] [DecidableEq E] (hg : Core g) (v : V)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f) :
    Piece rung (fun _ => 3) (pins g) := by
  refine ⟨three_flexible hg v hc,fun _ => by decide,
    fun _ => by simp [rung],fun i _ _ => by simp [pins,hg.loopless i],?_⟩
  intro f
  let q (x : V) := f (x,0) + f (x,1)
  have hp (e : E) : (∑ p, f (pins g e p)) = q (g e).1 + q (g e).2 := by
    simp [pins,q,Fintype.sum_prod_type,Fintype.sum_bool,layers,add_comm]
  simp only [hp,hg.regular,Fintype.sum_prod_type,layers,rung]
  change (∑ x, q x) + 3 * ∑ x, q x = 4 * ∑ x, q x
  omega

theorem Piece.reindex (hg : Piece g n A) (ρ : K ≃ H) :
    Piece g n (A ∘ ρ) := by
  refine ⟨hg.rule.reindex ρ,hg.cap,hg.loops,fun i => hg.separate (ρ i),?_⟩
  intro f
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp ρ (fun i => ∑ p, f (A i p))]
  exact hg.degrees f

theorem Piece.splice (hg : Piece g n a) (hl : Piece l m b) (π : Pin ≃ Pin) :
    Piece (Rungs.splice g a l b π) (quota n m) (remaining a b) := by
  refine ⟨hg.rule.splice hl.rule π,?_,?_,?_,?_⟩
  · rintro (e|e|p)
    · exact hg.cap e
    · exact hl.cap e
    exact le_rfl
  · rintro (e|e|p) <;> simp [Rungs.splice,TwoPort.junction,hg.loops,hl.loops]
  · rintro (i|j) x y <;> simp [remaining,hg.separate,hl.separate]
  intro f
  have h₁ := hg.degrees (f ∘ Sum.inl)
  have h₂ := hl.degrees (f ∘ Sum.inr)
  rw [Fintype.sum_option] at h₁ h₂
  rw [← Equiv.sum_comp π (fun p => (f ∘ Sum.inr) (b none p))] at h₂
  simp only [Fintype.sum_sum_type,Rungs.splice,TwoPort.junction,remaining,
    Function.comp_apply,sum_add_distrib] at h₁ h₂ ⊢
  omega

#print axioms Core.piece
#print axioms Piece.splice

end
end RailBridge.Rungs
