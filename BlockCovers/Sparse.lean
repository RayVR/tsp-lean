import BlockCovers.Transport

/-!
# Minimality from the internal edge counts

For a quartic graph a six-edge shore on s cities has 2s−3 internal
edges. A template with smaller counts on proper subsets thus gives
a minimal shore.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {W F V E : Type} [Fintype W] [Fintype F] [Fintype V] [Fintype E]
    [DecidableEq V] {d : F → W × W} {g : E → V × V} {S : Finset V}
    {φ : W ≃ ↥S} {ψ : F ≃ ↥(inside g S)}

/-- A proper subset on at least three cities uses fewer than twice
its order minus three edges. -/
def Sparse (d : F → W × W) : Prop :=
  ∀ y : W → Bool, 3 ≤ minority y false → minority y false < Fintype.card W →
    (∑ e, if y (d e).1 ∧ y (d e).2 then 1 else 0) + 3 < 2 * minority y false

omit [Fintype V] in
theorem Sparse.smaller (h : Sparse d)
    (he : ∀ e, Prod.map φ φ (d e) = paidGraph g S (ψ e) ∨
      Prod.map φ φ (d e) = (paidGraph g S (ψ e)).swap)
    {A : Finset V} (ha : A ⊂ S) (hn : 3 ≤ A.card) :
    (inside g A).card + 3 < 2 * A.card := by
  let y := fun v : W => decide ((φ v).val ∈ A)
  have hsize : minority y false = A.card := by
    rw [minority,Equiv.sum_comp φ (fun v : ↥S => jump (decide (v.val ∈ A)) false),
      sum_coe_sort S (fun v => jump (decide (v ∈ A)) false)]
    have hh : (S.filter fun v => v ∈ A) = A := by
      ext v
      exact mem_filter.trans (and_iff_right_of_imp fun h => ha.1 h)
    simpa [jump,card_filter] using congrArg card hh
  have hsmall : minority y false < Fintype.card W := by
    rw [hsize,Fintype.card_congr φ,Fintype.card_coe]
    exact card_lt_card ha
  have hs := h y (by rwa [hsize]) hsmall
  have hh : ((inside g S).filter fun e => (g e).1 ∈ A ∧ (g e).2 ∈ A) = inside g A := by
    ext e
    simp only [mem_filter,mem_inside]
    exact and_iff_right_of_imp fun h => ⟨ha.1 h.1,ha.1 h.2⟩
  have hi := mapped_sum he
    (fun v w => if v.val ∈ A ∧ w.val ∈ A then 1 else 0 : ↥S → ↥S → ℕ)
    (by intro v w; simp [and_comm])
  simp only [paidGraph] at hi
  rw [sum_coe_sort (inside g S)
    (fun e => if (g e).1 ∈ A ∧ (g e).2 ∈ A then 1 else 0),
    ← card_filter (fun e => (g e).1 ∈ A ∧ (g e).2 ∈ A) (inside g S),hh] at hi
  rw [hsize] at hs
  simpa only [y,decide_eq_true_eq,hi] using hs

#print axioms Sparse.smaller

end
end RailBridge.SixBlock.Cover
