import TurnJoins.Alignment
import RankSplice

/-!
# Composition of the repair allowances

The inserted shore pays only for its internal edges. The exterior
pays for each other edge, including the four ports.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {S : Finset V} {J : Type} {x y : J → E → Bool}

theorem paint_cost (hg : Quartic g) (ha : Quartic (sideGraph g S))
    (hb : Quartic (sideGraph g Sᶜ)) (r : S) (j : J) (b : Bool) (P : Finset E) :
    repairRank g (color (paint g S x y j) b) P ≤
      repairRank (interior (sideGraph g S) r) (color (x j) b) (P ∩ inside g S) +
      repairRank (sideGraph g Sᶜ) (color (y j) b) (P \ inside g S) := by
  letI : Nonempty V := ⟨r.val⟩
  let l : Option ↥(Sᶜ) → V := Option.elim' r.val Subtype.val
  let d : ↥S → V := Subtype.val
  have hcover (v : V) : (∃ u, d u = v) ∨ ∃ w, l w = v := by
    by_cases h : v ∈ S
    · exact .inl ⟨⟨v,h⟩,rfl⟩
    exact .inr ⟨some ⟨v,mem_compl.mpr h⟩,rfl⟩
  obtain ⟨f,hf,he⟩ := repair_rank_labels (connected_of_four_cuts hg.cuts) (color (paint g S x y j) b) P
  have hr : (univ.image f).card - 1 =
      (univ.image (f ∘ d)).card - 1 + ((univ.image (fuseLabels d f ∘ l)).card - 1) := by
    exact_mod_cast fuseLabels_rank d l hcover ⟨r,none,rfl⟩ f
  rw [← he,hr]
  apply Nat.add_le_add
  · apply labels_le_repair_rank (interior_connected ha r)
    intro e h
    by_cases h₁ : (g e).1 ∈ S <;> by_cases h₂ : (g e).2 ∈ S <;>
      simp [Paired.interior,sideGraph,sideVertex,h₁,h₂,d]
    apply hf
    simpa [color,paint,h₁,h₂] using h
  have hh (v : V) : fuseLabels d f (l (sideVertex Sᶜ v)) = fuseLabels d f v := by
    by_cases h : v ∈ S
    · rw [side_none _ (by simpa using h)]
      exact (fuseLabels_same d f r).trans (fuseLabels_same d f ⟨v,h⟩).symm
    simp [sideVertex,h,l]
  apply labels_le_repair_rank (connected_of_four_cuts hb.cuts)
  intro e h
  simp only [Function.comp_apply,sideGraph,hh]
  by_cases hi : (g e).1 ∈ S ∧ (g e).2 ∈ S
  · exact (fuseLabels_same d f ⟨_,hi.1⟩).trans (fuseLabels_same d f ⟨_,hi.2⟩).symm
  have hx := hf e (by simpa [color,paint,hi] using h)
  simp only [fuseLabels,hx]

variable [Fintype J] {m : ℕ}

theorem paint_budget (hg : Quartic g) (ha : Quartic (sideGraph g S))
    (hb : Quartic (sideGraph g Sᶜ)) (r : S)
    (hx : ∀ P, (∑ j, pairCost (interior (sideGraph g S) r) (x j) P) ≤ 199*m*P.card)
    (hy : ∀ P, (∑ j, pairCost (sideGraph g Sᶜ) (y j) P) ≤ 199*m*P.card) (P : Finset E) :
    (∑ j, pairCost g (paint g S x y j) P) ≤ 199*m*P.card := by
  have h := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun b _ =>
    paint_cost (x := x) (y := y) hg ha hb r j b P
  simp only [sum_add_distrib] at h
  exact h.trans ((Nat.add_le_add (hx _) (hy _)).trans_eq (by rw [← mul_add,card_inter_add_card_sdiff]))

#print axioms paint_budget

end
end RailBridge.FactorSwap
