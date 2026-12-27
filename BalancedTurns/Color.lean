import BalancedTurns.Separate

/-!
# Distinct colors on two prescribed edges

Split each vertex by a factor of degree two. Give the resulting
bipartite graph a proper coloring with two colors. The factor bit
and the new color together give four colors.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

theorem proper_refinement (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hX : ∀ v, (X ∩ star g v).card = 2) :
    ∃ k, Proper g k ∧ ∀ e f, k e = k f → (e ∈ X ↔ f ∈ X) := by
  choose p hp using side_end hz
  let t (e) := decide (e ∈ X)
  let side (c : Bool) (e : E) := (p c e,t e)
  have hs (c : Bool) (w : {v // z v = c} × Bool) :
      (univ.filter fun e => side c e = w).card = 2 := by
    obtain ⟨v,q⟩ := w
    have ht : (star g v.val ∩ X).card = 2 := by rw [inter_comm,hX]
    cases q
    · have he : (univ.filter fun e => side c e = (v,false)) = star g v.val \ X := by
        ext e
        simp [side,t,hp]
      rw [he]
      have := card_sdiff_add_card_inter (star g v.val) X
      rw [hg.degree,ht] at this
      omega
    have he : (univ.filter fun e => side c e = (v,true)) = star g v.val ∩ X := by
      ext e
      simp [side,t,hp]
    rwa [he]
  obtain ⟨l,h₁,h₂⟩ := CutParityLaw.regular_coloring 2 _ _ (hs false) (hs true)
  let label : Bool × Fin 2 ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  let k (e) := label (t e,l e)
  refine ⟨k,?_,fun e f h => ?_⟩
  · intro v
    have h (i : Fin 4) : ∃ e, e ∈ star g v ∧ k e = i := by
      obtain ⟨⟨b,j⟩,rfl⟩ := label.surjective i
      have hw (c : Bool) (w : {v // z v = c}) : ∃! e, side c e = (w,b) ∧ l e = j := by
        cases c
        · exact h₁ _ _
        exact h₂ _ _
      obtain ⟨e,⟨he,ht⟩,_⟩ := hw (z v) ⟨v,rfl⟩
      simp only [side,Prod.mk.injEq,hp] at he
      exact ⟨e,he.1,by rw [← ht,← he.2]⟩
    choose a ha using h
    have hi : Function.Injective a :=
      fun i j he => (ha i).2.symm.trans ((congrArg k he).trans (ha j).2)
    refine ⟨a,hi,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => (ha i).1)) ?_,
      fun i => (ha i).2⟩
    rw [hg.degree,card_image_of_injective _ hi]
    simp
  have he : t e = t f := congrArg Prod.fst (label.injective h)
  simpa [t] using he

theorem separating_coloring (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hab : a ≠ b) :
    ∃ k, Proper g k ∧ k a ≠ k b := by
  obtain ⟨X,hX,hs⟩ := separating_factor hg hz hab
  obtain ⟨k,hk,he⟩ := proper_refinement hg hz hX
  exact ⟨k,hk,fun h => hs (he a b h)⟩

#print axioms separating_coloring


end
end RailBridge.FactorSwap
