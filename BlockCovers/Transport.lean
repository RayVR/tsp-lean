import BlockCovers.Minimal
import TripleLines.Expanders

/-!
# Cut sizes and costs under a change of indices

Each edge can reverse its two ends independently.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {W F V E : Type} [Fintype F] [Fintype E]
    {d : F → W × W} {g : E → V × V} {φ : W ≃ V} {ψ : F ≃ E}

theorem mapped_sum (he : ∀ e, Prod.map φ φ (d e) = g (ψ e) ∨ Prod.map φ φ (d e) = (g (ψ e)).swap)
    {R : Type} [AddCommMonoid R] (c : V → V → R) (cs : ∀ u v, c u v = c v u) :
    (∑ e, c (φ (d e).1) (φ (d e).2)) = ∑ e, c (g e).1 (g e).2 := by
  rw [← Equiv.sum_comp ψ (fun e => c (g e).1 (g e).2)]
  apply sum_congr rfl
  intro e _
  change c (Prod.map φ φ (d e)).1 (Prod.map φ φ (d e)).2 = _
  rcases he e with h|h
  · rw [h]
  rw [h]
  exact cs _ _

theorem mapped_six [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (he : ∀ e, Prod.map φ φ (d e) = g (ψ e) ∨ Prod.map φ φ (d e) = (g (ψ e)).swap)
    (h6 : SixCuts g) : SixCuts d := by
  apply (six_iff d).mpr
  intro f hf
  have h (b) : 2 ≤ minority (f ∘ φ.symm) b := by
    rw [minority,Function.comp_def,Equiv.sum_comp φ.symm (fun v => jump (f v) b)]
    exact hf b
  have hs := (six_iff g).mp h6 (f ∘ φ.symm) h
  have h' := mapped_sum he (fun i j => jump (f (φ.symm i)) (f (φ.symm j)))
    (by intro i j; simp [jump,eq_comm])
  simp only [Equiv.symm_apply_apply] at h'
  unfold boundary
  rw [h']
  exact hs

#print axioms mapped_sum
#print axioms mapped_six

end
end RailBridge.SixBlock.Cover
