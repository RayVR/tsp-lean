import LinkPaths.Exchange

/-!
# Move a pair with equal colors

A pair uses the same color a on its two edges. Move one edge to b.
Also move the a edge of each pair with colors a and b.
Only these latter pairs can acquire equal colors, always b.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E I J : Type} [DecidableEq E] [DecidableEq I]
    {g : E → V × V} {D : Finset E} {p q : E → I} {a b : I}
    {u : J × Bool → E} {K : Finset J} {j : J}

/-- Pairs with one edge of each indicated color. -/
def between (K : Finset J) (u : J × Bool → E) (p : E → I) (a b : I) :=
  K.filter fun i => ∃ t, p (u (i,t)) = a ∧ p (u (i,!t)) = b

omit [DecidableEq E] in
theorem mem_between {i : J} :
    i ∈ between K u p a b ↔ i ∈ K ∧ ∃ t, p (u (i,t)) = a ∧ p (u (i,!t)) = b :=
  mem_filter

/-- The only possible new equalities have color b.
No other color c gains a pair with b. -/
theorem change_pair [Fintype E]
    (hu : Function.Injective u) (hp : ∀ i, Connected g (D.filter fun e => p e = i))
    (he : ∀ t, p (u (j,t)) = a)
    (hs : ∀ i ∈ K, i ≠ j → p (u (i,false)) ≠ p (u (i,true))) (hab : a ≠ b) :
    ∃ q : E → I, (∀ i, Connected g (D.filter fun e => q e = i)) ∧
    (∀ i ∈ K, q (u (i,false)) = q (u (i,true)) →
      i ∈ between K u p a b ∧ (∀ t, q (u (i,t)) = b)) ∧
    ∀ c, c ≠ a → c ≠ b → between K u q b c ⊆ between K u p b c := by
  classical
  let M := univ.filter fun e => e = u (j,false) ∨
    ∃ i t, e = u (i,t) ∧ p (u (i,!t)) = b
  obtain ⟨q,hq,ha,hb,h⟩ := exchange hp hab M
  have hj' : q (u (j,false)) = b ∧ q (u (j,true)) = a := by
    rw [ha _ (he _),ha _ (he _)]
    simp [M,hu.eq_iff,he,hab]
  have move (i : J) (t : Bool) (hi : i ≠ j) (hm : p (u (i,t)) = a) :
      q (u (i,t)) = if p (u (i,!t)) = b then b else a := by
    rw [ha _ hm]
    cases t <;> simp [M,hu.eq_iff,hi]
  have keep (e : E) (c : I) (hc : c ≠ a) (hd : c ≠ b) (hx : q e = c) : p e = c := by
    by_cases hu : p e = a
    · rw [ha _ hu] at hx
      split at hx <;> exact absurd hx.symm (by assumption)
    by_cases hv : p e = b
    · rcases hb _ hv with ht|ht
      · exact (hc (hx.symm.trans ht)).elim
      · exact (hd (hx.symm.trans ht)).elim
    exact (h _ hu hv).symm.trans hx
  refine ⟨q,hq,?_,?_⟩
  · intro i hi hij
    have hi' : i ≠ j := by rintro rfl; exact hab (hj'.2.symm.trans (hij.symm.trans hj'.1))
    have hit (t) : q (u (i,!t)) = q (u (i,t)) := by
      cases t
      · exact hij.symm
      exact hij
    have hcolor (t) : p (u (i,t)) = a ∨ p (u (i,t)) = b := by
      by_cases h₁ : p (u (i,t)) = a
      · exact Or.inl h₁
      by_cases h₂ : p (u (i,t)) = b
      · exact Or.inr h₂
      exfalso
      have h₁ := keep _ _ h₁ h₂ ((hit t).trans (h _ h₁ h₂))
      cases t
      · exact hs i hi hi' h₁.symm
      exact hs i hi hi' h₁
    obtain ⟨t,ht,ht'⟩ : ∃ t, p (u (i,t)) = a ∧ p (u (i,!t)) = b := by
      rcases hcolor false with h₁|h₁ <;> rcases hcolor true with h₂|h₂
      · exact (hs _ hi hi' (h₁.trans h₂.symm)).elim
      · exact ⟨false,h₁,h₂⟩
      · exact ⟨true,h₂,h₁⟩
      exact (hs _ hi hi' (h₁.trans h₂.symm)).elim
    have htq : q (u (i,t)) = b := by rw [move i t hi' ht,if_pos ht']
    refine ⟨mem_between.mpr ⟨hi,t,ht,ht'⟩, fun z => ?_⟩
    cases t <;> cases z <;> first | exact htq | exact hij.trans htq | exact hij.symm.trans htq
  intro c hc hd i hi
  obtain ⟨hi,t,ht,hs'⟩ := mem_between.mp hi
  have hy := keep _ _ hc hd hs'
  refine mem_between.mpr ⟨hi,t,?_,hy⟩
  have hi' : i ≠ j := by rintro rfl; exact hc (hy.symm.trans (he _))
  by_cases h₁ : p (u (i,t)) = a
  · rw [move i t hi' h₁,hy,if_neg hd] at ht
    exact (hab ht).elim
  exact Classical.byContradiction fun h₂ => h₂ ((h _ h₁ h₂).symm.trans ht)

#print axioms change_pair

end
end RailBridge.Precolor
