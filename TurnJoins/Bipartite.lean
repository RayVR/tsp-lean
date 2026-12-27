import TurnJoins.Pieces

/-!
# A bipartition across all the cuts

Each contraction gives one bit. A crossing edge changes both bits.
Add the shore bit so that every edge changes an odd number of bits.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem side_distinct (S : Finset V) (h : u ≠ v) (hh : u ∈ S ∨ v ∈ S) :
    sideVertex S u ≠ sideVertex S v := by
  by_cases hi : u ∈ S <;> by_cases hj : v ∈ S <;>
    simp [sideVertex,hi,hj,Subtype.ext_iff,h]
  tauto

theorem TenPieces.bipartite (h : TenPieces g) :
    ∃ z : V → Bool, ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2 := by
  induction h with
  | one hl => exact hl.sides
  | balanced hl => exact ⟨_,hl.parts⟩
  | @join V _ _ g S _ _ _ hl _ ih =>
    obtain ⟨x,hx⟩ := hl.sides
    obtain ⟨y,hy⟩ := ih
    refine ⟨fun v => Bool.xor (Bool.xor (x (sideVertex S v)) (y (sideVertex Sᶜ v))) (decide (v ∈ S)),?_⟩
    intro e he
    have ha : (x (sideVertex S (g e).1) ≠ x (sideVertex S (g e).2)) ↔
        (g e).1 ∈ S ∨ (g e).2 ∈ S := by
      refine ⟨fun hu => ?_,fun hh => hx e (side_distinct S he hh)⟩
      apply or_iff_not_imp_left.mpr
      intro h₁
      refine Classical.byContradiction fun h₂ => ?_
      rw [side_none S h₁,side_none S h₂] at hu
      exact hu rfl
    have hb : (y (sideVertex Sᶜ (g e).1) ≠ y (sideVertex Sᶜ (g e).2)) ↔
        (g e).1 ∉ S ∨ (g e).2 ∉ S := by
      simp only [← mem_compl (s := S)]
      refine ⟨fun hu => ?_,fun hh => hy e (side_distinct Sᶜ he hh)⟩
      apply or_iff_not_imp_left.mpr
      intro h₁
      refine Classical.byContradiction fun h₂ => ?_
      rw [side_none Sᶜ h₁,side_none Sᶜ h₂] at hu
      exact hu rfl
    exact (show ∀ a b c d i j : Bool, (a ≠ b ↔ i ∨ j) →
      (c ≠ d ↔ ¬ i ∨ ¬ j) → Bool.xor (Bool.xor a c) i ≠ Bool.xor (Bool.xor b d) j by decide) _ _ _ _ _ _
      (by simpa only [decide_eq_true_eq] using ha) (by simpa only [decide_eq_true_eq] using hb)

#print axioms TenPieces.bipartite


end
end RailBridge.FactorSwap
