import ChainSigned

/-!
Subdivision of two or three fixed links keeps all signed constraints.
The third link supplies the two specified endpoints when only two links change.
-/

namespace TerminalChains
open LiftedSubtour FractionalCuts StretchRails

/-- A signed solution on the specified number of vertices. -/
theorem signed_stretch (n h d : ℕ) (third : Bool) (hh : 3 ≤ h)
    (hn : 44*d + 54 + (2 + if third then 1 else 0) * (h-1) ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (l : W → Fin 3) (p : W → ℕ)
        (M : Finset (W × W) → ℝ) (s t : W),
      Fintype.card W = n ∧ Signed d M ∧
      (∀ r : ℕ, 4*(97*r+22)^2+5*(97*r+22) ≤ d → SubtourSquares.SubtourSOS r M) ∧
      (∀ v, p v ≤ h) ∧
      (∀ i : Fin 3, i ≠ 2 ∨ third = true → ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      InteriorUnique h l p ∧
      (third = false → l s = 2 ∧ p s = 0 ∧ l t = 2 ∧ p t = h ∧ M {(s,t)} = 1 ∧
        ∀ v, l v = 2 → p v = 0 ∨ p v = h) ∧
      n = boundaryCount h p + (2 + if third then 1 else 0) * (h-1) ∧
      (Finset.univ.filter fun v => p v = h).card = 22*d+27 ∧
      objective (graphDist h l p) (fun u v => M {(u,v)}) =
        (Fintype.card W : ℝ) + (if third then 0 else (h:ℝ)-1) := by
  let a := n - (2 + if third then 1 else 0) * (h-1)
  have ha : 44*d + 54 ≤ a := by unfold a; omega
  obtain ⟨V,iV,eV,l,p,s,t,M,hV,hp,hend,hM,hsq,hf,hendcount,hcost⟩ := signed_base d h a hh ha
  have hbound (v) : p v ≤ h := by rcases hp v with e|e <;> omega
  have hr (i) : M {(t i,s i)} = 1 := (hM.base.symm _ _).trans (hf i)
  obtain ⟨W,iW,eW,L,P,N,S,T,hN,hS,hT,hF,_,hP,hcov,hobj,hgraph,hbd,hu,hl,hcard,
      hkeep,hright⟩ :=
    exists_stretched_core (sos := false) third (by omega : 2 ≤ h) l p hbound s t hend
      hM (by simp) hf hr
  have hw : Fintype.card W = n := by
    rw [hcard,hV]
    unfold a
    omega
  have hb : boundaryCount h p = a := by simp [boundaryCount,hp,hV]
  refine ⟨W,iW,eW,L,P,N,S 2,T 2,hw,hN,(fun r hb => hkeep r (hsq r hb)),hP,hcov,hu hp,?_,?_,hright.trans hendcount,?_⟩
  · intro e
    refine ⟨(hS 2).1,?_,(hT 2).1,(hT 2).2,hF 2,hl e hp⟩
    simpa only [e,↓reduceIte,Bool.false_eq_true] using (hS 2).2
  · rw [hbd,hb,← hV,← hcard,hw]
  · rw [hgraph,hcost,hcard,hV]
    cases third <;> norm_num [Nat.cast_sub (show 1 ≤ h by omega)]
    ring

#print axioms signed_stretch

end TerminalChains
