import ChainStretch
import CappedCharge
import CappedMap
import CappedRails
import GraphHierarchy
import SupportCharge

/-!
The three long rails have two short triangles at their ends.
Each group of hub vertices fits on the outer segments of the rails.
The potential bound charges only edges with a hub endpoint.
-/

namespace CappedRails
open Finset LiftedSubtour StandardSA StretchRails

variable {U V : Type} [Fintype U] [LinearOrder U] [Fintype V] [DecidableEq V]

/-- The left count equals the total minus the right count. -/
theorem endpoint_cards (h b : ℕ) (hh : 3 ≤ h) (p : V → ℕ)
    (hb : boundaryCount h p = 2*b)
    (hr : (univ.filter fun v => p v = h).card = b) :
    (univ.filter fun v => p v = 0).card = b := by
  let A := univ.filter fun v => p v = 0
  let B := univ.filter fun v => p v = h
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro v ha hb
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  have he : boundaryCount h p = A.card + B.card := by
    unfold boundaryCount A B
    rw [filter_or,card_union_of_disjoint hd]
  change B.card = _ at hr
  change A.card = _
  omega

/-- For each choice of labels, the two standard hierarchies have the same fractional matrix. -/
theorem witness (H d : ℕ) (hsize : 44*d+19 ≤ H)
    (e : U ≃ City H) :
    let c := fun u v => ((graph H).dist (e u) (e v) : ℝ)
    ∃ x : U → U → ℝ,
      objective c x ≤ 3*((H:ℝ)+1) + 12*(22*d+9)*(44*d+17) ∧
      (∀ t, t ≤ 3*d → ∃ y, Feasible t y ∧ projection y = x) ∧
      (∀ k : ℕ, 1 ≤ k → 4*(97*k+22)^2+5*(97*k+22) ≤ 3*d → ∀ r, 1 ≤ r → r ≤ k+1 →
        ∃ y, StandardSOS.Feasible r y ∧ projection y = x) := by
  obtain ⟨h,hh,he⟩ : ∃ h, 3 ≤ h ∧ H = h+2*(22*d+8) :=
    ⟨H-2*(22*d+8),by omega,by omega⟩
  subst H
  intro c
  let L := 22*d+8
  let n := 3*(h+2*L+1)
  obtain ⟨V,iV,eV,l,p,M,_,_,hcard,hM,hsq,hp,hcover,hu,_,hc,hr,hval⟩ :=
    TerminalChains.signed_stretch n h (3*d) true hh (by simp; unfold n L; omega)
  simp only [↓reduceIte,add_zero] at hc hval
  have hb : boundaryCount h p = 6*(L+1) := by unfold n L at *; omega
  have hr' : (univ.filter fun v => p v = h).card = 3*(L+1) := by unfold L; omega
  obtain ⟨g,hleft,hright,hint⟩ := exists_equiv h L hh l p hp
    (fun i => hcover i (Or.inr rfl)) hu (endpoint_cards h _ hh p (by omega) hr') hr'
  let a : U ≃ V := e.trans g.symm
  let m := SAPrismGauge.pullMoment a M
  have ha : Signed (3*d) m := SAPrismGauge.signed_comap a hM
  refine ⟨fun u v => m {(u,v)},?_,?_,?_⟩
  · let w := fun u v => ((graph (h+2*L)).dist (g u) (g v) : ℝ)
    let φ := fun u => if p u = 0 ∨ p u = h then 2*(L:ℝ)+1 else 0
    have hw (u v) (hv : graphDist h l p u v = 1) : w u v ≤ 1 + φ u + φ v := by
      rw [show w u v = _ from distance _ (by omega) (g u) (g v)]
      exact charge h L hh l p hp g hleft hright hint u v hv
    have hcost := FractionalCuts.objective_support_gauge hM.projection
      (c := graphDist h l p) (fun u v huv => by
        rw [graphDist,if_neg huv]
        exact le_max_left _ _) hval w φ hw
    have hφ : ∑ v, φ v = (6*((L:ℝ)+1))*(2*L+1) := by
      unfold φ
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      unfold boundaryCount at hb
      rw [hb]
      push_cast
      rfl
    have heq : c = fun u v => w (a u) (a v) := by
      funext u v
      simp [a,w,c,L]
    rw [heq,show (fun u v => m {(u,v)}) = fun u v => M {(a u,a v)} from
      funext fun u => funext fun v => SAPrismGauge.pullMoment_singleton a M u v]
    rw [SAPrismGauge.objective_comap a w (fun u v => M {(u,v)})]
    refine le_trans hcost ?_
    rw [hcard,hφ]
    unfold n L
    push_cast
    linarith
  · intro t ht
    exact ⟨_,of_signed (ha.mono ht),funext fun i => funext (projection_ofOrdered (ha.mono ht) i)⟩
  · intro k hk hb r hr hkr
    have hq := SquareRelabel.subtourSOS_comap a (hsq k hb)
    exact ⟨_,StandardSOS.of_subtourSOS hk hr hkr hq,
      funext fun i => funext (StandardSOS.projection_ofOrdered hr hq i)⟩

#print axioms witness

end CappedRails
