import SpliceBounds

/-!
# Two copies of a vertex at distance zero

A splice with the zero triangle duplicates a vertex.
The copy can be the root for the next splice.
-/

namespace HalfCuts.SpliceBounds
open TSPRealTours FractionalCuts

private theorem triangle {k : ℕ} :
    SpliceBounds k (fun _ _ : Option Bool => 0) 0 0 := by
  have ht : IsTour none [some true,some false] := by
    unfold IsTour
    decide
  obtain ⟨x,hx,_⟩ := tour_closure (by decide) ht
  refine ⟨fun _ => rfl,fun _ _ => rfl,
    ⟨x,(rounded_iff hx.1).mpr (hx.denominator (by decide)),by simp [objective]⟩,
    ⟨_,_,ht,by simp [pathCost]⟩,?_⟩
  intro W _ _ f hf z hz hd
  simp [objective]

private def dupEquiv {V : Type} [DecidableEq V] (r : V) :
    Option V ≃ ({v // v ≠ r} ⊕ Bool) :=
  let A := {v // v ≠ r}
  (Equiv.optionEquivSumPUnit V).trans <|
    ((Equiv.sumCongr ((Equiv.optionSubtypeNe r).symm.trans (Equiv.optionEquivSumPUnit A))
      (Equiv.refl PUnit.{1}))).trans <|
    (Equiv.sumAssoc A PUnit.{1} PUnit.{1}).trans <|
    Equiv.sumCongr (Equiv.refl _) Equiv.boolEquivPUnitSumPUnit.symm

private theorem dup_map {V : Type} [DecidableEq V] (r : V) (a : Option V) :
    (Equiv.optionSubtypeNe r) (leftMap (dupEquiv r a)) = a.getD r := by
  cases a with
  | none => rfl
  | some v =>
    by_cases hv : v = r
    · subst v
      simp [dupEquiv,Equiv.optionSubtypeNe_symm_self,Equiv.sumAssoc,leftMap]
    simp [dupEquiv,Equiv.optionSubtypeNe_symm_of_ne hv,Equiv.sumAssoc,leftMap]

theorem duplicate {V : Type} [Fintype V] [DecidableEq V]
    {k : ℕ} {p q : ℝ} {c : V → V → ℝ}
    (h : SpliceBounds k c p q) (hn : 3 ≤ Fintype.card V) (r : V) :
    SpliceBounds k (fun a b : Option V => c (a.getD r) (b.getD r)) p q := by
  have he := h.relabel (Equiv.optionSubtypeNe r)
  have hc := (Fintype.card_congr (Equiv.optionSubtypeNe r)).symm
  have hz := he.splice triangle (hc ▸ hn) (by decide)
  have hb := hz.relabel (dupEquiv r)
  simpa only [spliceCost,dup_map,add_zero] using hb

#print axioms duplicate
end HalfCuts.SpliceBounds
