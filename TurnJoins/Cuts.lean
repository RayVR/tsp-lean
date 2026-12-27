import TurnJoins.Pieces

/-!
# Cuts across several pieces

Take two vertices of different colors on opposite shores. Give each
contracted root the color of the opposite vertex. An edge of the join
can contribute at most one extra unit to the sum of the two boundaries.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

omit [Fintype E] [DecidableEq E] in
private theorem across (S : Finset V) (r : S) (s : ↥Sᶜ)
    {f : V → Bool} (hf : PathSubtour.Nonconstant f) :
    ∃ u : S, ∃ v : ↥Sᶜ, f u.val ≠ f v.val := by
  by_contra! h
  have he (w : V) : f w = f r.val := by
    by_cases hw : w ∈ S
    · exact (h ⟨w,hw⟩ s).trans (h r s).symm
    exact (h r ⟨w,mem_compl.mpr hw⟩).symm
  obtain ⟨u,v,hne⟩ := hf
  exact hne ((he u).trans (he v).symm)

omit [DecidableEq E] in
theorem TenPieces.cuts (h : TenPieces g) (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ boundary g f := by
  induction h with
  | one hl =>
    apply hl.cuts f 1 le_rfl (by decide)
    obtain ⟨u,v,hu⟩ := hf
    intro b
    apply card_pos.mpr
    rcases (show ∀ x y w : Bool, x ≠ y → x = w ∨ y = w by decide) _ _ b hu with hv|hv
    · exact ⟨u,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  | @join V _ _ g S r s hc hl _ ih =>
    obtain ⟨u,v,hu⟩ := across S r s hf
    let l : Option S → Bool := fun | none => f v.val | some w => f w.val
    let t : Option ↥Sᶜ → Bool := fun | none => f u.val | some w => f w.val
    have ha : 4 ≤ boundary (sideGraph g S) l := by
      refine hl.cuts l 1 le_rfl (by decide) fun b => card_pos.mpr ?_
      rcases (show ∀ x y w : Bool, x ≠ y → x = w ∨ y = w by decide) _ _ b hu with hv|hv
      · exact ⟨some u,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
      exact ⟨none,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    have hb := ih t ⟨none,some v,hu⟩
    have hh : boundary (sideGraph g S) l + boundary (sideGraph g Sᶜ) t ≤
        boundary g f + 4 := by
      rw [← hc,root_size]
      unfold boundary
      rw [← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      have h₁ (w) : l (sideVertex S w) = if w ∈ S then f w else f v.val := by
        by_cases hw : w ∈ S <;> simp [sideVertex,hw,l]
      have h₂ (w) : t (sideVertex Sᶜ w) = if w ∈ S then f u.val else f w := by
        by_cases hw : w ∈ S <;> simp [sideVertex,hw,t]
      simp only [sideGraph,h₁,h₂]
      have hm : ∀ a b c d i j : Bool, c ≠ d →
          jump (if i then a else d) (if j then b else d) +
            jump (if i then c else a) (if j then c else b) ≤ jump a b + jump i j := by decide
      simpa only [decide_eq_true_eq] using hm (f (g e).1) (f (g e).2) _ _
        (decide ((g e).1 ∈ S)) (decide ((g e).2 ∈ S)) hu
    omega

#print axioms TenPieces.cuts


end
end RailBridge.FactorSwap
