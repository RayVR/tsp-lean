import RingDistance
import RingMap
import PathCharge
import PathProjection
import CappedWitness

/-!
The left and right hubs occupy short arcs about the two path endpoints.
The unit edges on the two open rails keep their costs.
-/

namespace RingGap
open Finset StandardSA StretchRails

/-- The path endpoints are opposite vertices of the cycle. -/
def endpoints (h : ℕ) (hh : 3 ≤ h) : Edge (Fin (2*h)) :=
  ⟨(start h hh,finish h hh),by change 0 < h; omega⟩

/-- A single fractional path matrix works at all specified orders. -/
theorem witness (H d : ℕ) (hh₀ : 3 ≤ H) (hd : 1 ≤ d) (hsize : 44*d+19 ≤ H) :
    let c := fun u v => ((graph H).dist u v : ℝ)
    let e := endpoints H hh₀
    ∃ x : Fin (2*H) → Fin (2*H) → ℝ,
      objective c x ≤ 2*(H:ℝ) - 1 + 2*(44*d+54)*(22*d+27) ∧
      (∀ t, t ≤ d → ∃ y, PathSystems.SA e t y ∧ projection y = x) ∧
      (∀ k : ℕ, 1 ≤ k → 4*(97*k+22)^2+5*(97*k+22) ≤ d → ∀ r, 1 ≤ r → r ≤ k+1 →
        ∃ y, PathSystems.SOS e r y ∧ projection y = x) := by
  obtain ⟨h,hh,he⟩ : ∃ h, 3 ≤ h ∧ H = h+2*(11*d+13) :=
    ⟨H-2*(11*d+13),by omega,by omega⟩
  subst H
  intro c e
  let L := 11*d+13
  let n := 2*(h+2*L)
  obtain ⟨V,iV,eV,l,p,M,s,t,hcard,hM,hsq,hp,_,hu,hends,hc,hr,hval⟩ :=
    TerminalChains.signed_stretch n h d false hh (by simp; unfold n L; omega)
  obtain ⟨hls,hps,hlt,hpt,hfix,hempty⟩ := hends rfl
  simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hc hval
  have hb : boundaryCount h p = 2*(2*L+1) := by unfold n L at *; omega
  have hr' : (univ.filter fun v => p v = h).card = 2*L+1 := by unfold L; omega
  obtain ⟨g,hgs,hgt,hleft,hright,hint⟩ := exists_equiv h L hh l p s t hps hpt hp
    hempty hu (CappedRails.endpoint_cards h _ hh p hb hr') hr' hcard
  have hes : g.symm e.1.1 = s :=
    g.symm_apply_eq.mpr (Fin.ext hgs.symm)
  have het : g.symm e.1.2 = t :=
    g.symm_apply_eq.mpr (Fin.ext hgt.symm)
  let m := SAPrismGauge.pullMoment g.symm M
  have hf : m {e.1} = 1 := by
    change SAPrismGauge.pullMoment g.symm M {(e.1.1,e.1.2)} = _
    rw [SAPrismGauge.pullMoment_singleton,hes,het,hfix]
  have cs (u v) : c u v = c v u := congrArg Nat.cast SimpleGraph.dist_comm
  obtain ⟨x,hx,ha,hq⟩ := PathSystems.path_matrix e (SAPrismGauge.signed_comap g.symm hM) hf c cs
  refine ⟨x,?_,ha,fun k hk hk' => hq k hk (SquareRelabel.subtourSOS_comap _ (hsq k hk'))⟩
  let w := fun u v => c (g u) (g v)
  let φ := fun u => if p u = 0 ∨ p u = h then 2*(L:ℝ)+1 else 0
  let q : V → CappedRails.City (h+2*L) :=
    fun u => (lane (h+2*L) (g u),⟨pos (h+2*L) (g u), by unfold pos; split <;> omega⟩)
  have hw (u v) (hv : graphDist h l p u v = 1) : w u v ≤ 1 + φ u + φ v := by
    rw [show w u v = _ from distance_theta (h+2*L) hh₀ (g u) (g v)]
    have hq₀ (a) (ha : p a = 0) : (q a).2.val ≤ L := by
      have := hleft a ha
      dsimp only [q,pos]
      split <;> omega
    have hq₁ (a) (ha : p a = h) : h + L ≤ (q a).2.val := by
      have := hright a ha
      dsimp only [q,pos]
      split <;> omega
    have hq₂ (a) (h₀ : 0 < p a) (h₁ : p a < h) :
        (q a).1 = l a ∧ (q a).2.val = p a + L := by
      rcases hint a h₀ h₁ with ⟨hl,he⟩ | ⟨hl,he⟩
      · have hle : (g a).val ≤ h+2*L := by omega
        simp [q,lane,pos,hle,hl,he,show p a + L ≤ h + 2*L by omega]
      · have hle : ¬ (g a).val ≤ h+2*L := by omega
        simp only [q,lane,pos,hle,↓reduceIte,hl,true_and]
        omega
    refine le_trans ?_ (CappedRails.charge h L hh l p hp q hq₀ hq₁ hq₂ u v hv)
    exact le_add_of_nonneg_right (by split <;> norm_num)
  have hv : FractionalCuts.objective (graphDist h l p) (fun u v => M {(u,v)}) =
      (Fintype.card V : ℝ) + graphDist h l p s t - 1 := by
    have hne : s ≠ t := fun e => by subst e; omega
    have heq : graphDist h l p s t = h := by
      rw [graphDist,if_neg hne,ThetaMetric.dist_same h l p (hls.trans hlt.symm),hps,hpt]
      simp [Nat.dist,show 1 ≤ h by omega]
    rw [heq,hval]
    ring
  have hcost := FractionalCuts.path_support_gauge hM.projection
    (c := graphDist h l p) (fun u v huv => by rw [graphDist,if_neg huv]; exact le_max_left _ _)
    (fun u v => by
      by_cases h : u = v
      · rw [h]
      rw [graphDist,if_neg h,graphDist,if_neg (Ne.symm h),ThetaMetric.dist_symm])
    s t hfix hv w (fun u v => cs _ _) φ (by intro u; unfold φ; split <;> positivity) hw
  have hφ : ∑ v, φ v = (2*(2*(L:ℝ)+1))*(2*L+1) := by
    unfold φ
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    unfold boundaryCount at hb
    rw [hb]
    push_cast
    rfl
  have heq : c = fun u v => w (g.symm u) (g.symm v) := by
    funext u v
    simp [w]
  rw [hx,heq,show (fun u v => m {(u,v)}) = fun u v => M {(g.symm u,g.symm v)} from
    funext fun u => funext fun v => SAPrismGauge.pullMoment_singleton g.symm M u v]
  rw [SAPrismGauge.objective_comap g.symm w (fun u v => M {(u,v)})]
  dsimp only
  rw [hes,het]
  change objective w (fun u v => M {(u,v)}) ≤ _ at hcost
  rw [hcard,hφ] at hcost
  unfold n L at hcost
  push_cast at hcost ⊢
  linarith only [hcost]

#print axioms witness

end RingGap
