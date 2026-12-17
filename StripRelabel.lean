import ChainStretch
import SupportCharge
import GraphHierarchy

/-!
The three rails have labels from a finite interval.
The hierarchy matrix has support only on unit edges of the unweighted graph.
-/

namespace StripGap
open Finset StandardSA StretchRails

/-- The two hierarchies have the same matrix on the labeled rails. -/
theorem frame (n t : ℕ) (hn : 44*t+64 ≤ n) :
    ∃ (h : ℕ) (l : Fin n → Fin 3) (p : Fin n → ℕ) (x : Fin n → Fin n → ℝ),
      3 ≤ h ∧ n = boundaryCount h p + 3*(h-1) ∧ boundaryCount h p ≤ 44*t+56 ∧
      (∀ v, p v ≤ h) ∧
      (∀ i j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧ InteriorUnique h l p ∧
      FractionalCuts.SubtourFeasible x ∧
      FractionalCuts.objective (graphDist h l p) x = (Fintype.card (Fin n) : ℝ) ∧
      (∀ j, j ≤ t → ∃ y, Feasible j y ∧ projection y = x) ∧
      (∀ d : ℕ, 1 ≤ d → 4*(97*d+22)^2+5*(97*d+22) ≤ t → ∀ r, 1 ≤ r → r ≤ d+1 →
        ∃ y, StandardSOS.Feasible r y ∧ projection y = x) := by
  let h := (n - (44*t+54))/3 + 1
  have hh : 3 ≤ h := by unfold h; omega
  obtain ⟨V,iV,eV,L,P,M,_,_,hcard,hM,hsq,hp,hcover,hu,_,hcount,_,hval⟩ :=
    TerminalChains.signed_stretch n h t true hh (by simp; unfold h; omega)
  simp only [↓reduceIte,add_zero] at hcount hval
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let l := fun u => L (e u)
  let p := fun u => P (e u)
  let m := SAPrismGauge.pullMoment e M
  have ha := SAPrismGauge.signed_comap e hM
  have he : boundaryCount h p = boundaryCount h P := by
    unfold boundaryCount
    simpa only [sum_boole] using e.sum_comp (fun u => if P u = 0 ∨ P u = h then 1 else 0 : V → ℕ)
  refine ⟨h,l,p,fun u v => m {(u,v)},hh,by rw [he,hcount],?_,fun u => hp _,?_,?_,
    ?_,?_,?_,?_⟩
  · rw [he]
    unfold h at *
    omega
  · intro i j hj
    obtain ⟨u,hl,hp⟩ := hcover i (Or.inr rfl) j hj
    exact ⟨e.symm u,by simp [l,hl],by simp [p,hp]⟩
  · intro u v h₀ h₁ hl hp'
    exact e.injective (hu _ _ h₀ h₁ hl hp')
  · letI : DecidableEq (Fin n) := fun a b => LinearOrder.toDecidableEq a b
    convert ha.projection using 1
  · have hc : graphDist h l p = fun u v => graphDist h L P (e u) (e v) := by
      funext u v
      simp [graphDist,ThetaMetric.dist,l,p]
    change objective _ _ = _
    rw [hc,show (fun u v => m {(u,v)}) = fun u v => M {(e u,e v)} from
      funext fun u => funext fun v => SAPrismGauge.pullMoment_singleton e M u v]
    rw [SAPrismGauge.objective_comap e (graphDist h L P) (fun u v => M {(u,v)}),
      Fintype.card_fin,← hcard]
    exact hval
  · intro j hj
    letI : DecidableEq (Fin n) := fun a b => LinearOrder.toDecidableEq a b
    exact ⟨_,of_signed (ha.mono hj),funext fun i => funext (projection_ofOrdered (ha.mono hj) i)⟩
  · intro d hd hdt r hr hrd
    have hq := SquareRelabel.subtourSOS_comap e (hsq d hdt)
    exact ⟨_,StandardSOS.of_subtourSOS hd hr hrd hq,
      funext fun i => funext (StandardSOS.projection_ofOrdered hr hq i)⟩

#print axioms frame

end StripGap
