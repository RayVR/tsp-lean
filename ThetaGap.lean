import ThetaBase
import ThetaSharp
import ThetaUpper
import GraphicTour
import ThetaGraph
import GraphHierarchy
import ThetaLog

/-!
Three paths give connected unweighted graphs with exact fractional cost `n`.
The ratio of tour cost to fractional cost has lower bound `4/3 - 1/t`.
The bound holds through order `t+1` for sums of squares and level `t` for Sherali–Adams.
-/

namespace ThetaGap
open ThetaFrame ThetaSize TSPRealTours StandardSA

/-- An infinite family with a ratio that approaches four thirds at unbounded orders. -/
theorem graphic (t : ℕ) (ht : 1 ≤ t) :
    ∃ (n h : ℕ) (G : SimpleGraph (Fin n)),
      let c := fun u v => (G.dist u v : ℝ)
      64 ≤ n ∧ t ≤ n ∧ n ≤ (540*(t+1))^(540*(t+1)) ∧
      Real.log n / Real.log (Real.log n) ≤ 1080 * t ∧
      G.Connected ∧
      (∀ r, 1 ≤ r → r ≤ t+1 →
        IsLeast {b : ℝ | ∃ y, StandardSOS.Feasible r y ∧ objective c (projection y) = b}
          (n : ℝ)) ∧
      (∀ d, d ≤ t →
        IsLeast {b : ℝ | ∃ y, Feasible d y ∧ objective c (projection y) = b}
          (n : ℝ)) ∧
      (4/3 - 1/(t : ℝ)) * n ≤ (n:ℝ) + h - 3 ∧
      (n:ℝ) + h - 3 < 4/3 * n ∧
      IsLeast {b : ℝ | ∃ a l, IsTour a l ∧ pathCost c a l a = b} ((n:ℝ) + h - 3) ∧
      IsLeast {b : ℝ | ∃ (a : Fin n) (w : G.Walk a a), (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b}
        ((n:ℝ) + h - 3) := by
  obtain ⟨H,iH,eH,σ,hw,hb,h64,hsize,herr,hlog⟩ := exists_bounded_log t ht
  let n := cities t (Fintype.card H)
  let h := height t (Fintype.card H)
  have hk : 2*(t+1) ≤ colors t := by unfold colors width; omega
  have ha : 4 ≤ block t (Fintype.card H) := by
    have hs : 0 < Fintype.card H := by
      have hnon : (tips σ Finset.univ).Nonempty := Finset.card_pos.mp (by rw [hw.three]; omega)
      obtain ⟨x,_⟩ := hnon
      exact Fintype.card_pos_iff.mpr ⟨x.1⟩
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right 2 hs) (by omega : 2 ≤ 2 * colors t + 1)
  have hh : 2*(t+1) ≤ h := by
    dsimp only [h,height]
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (le_trans (by decide : 2 ≤ 4) ha)
  have htn : t ≤ n := by
    change t ≤ block t (Fintype.card H) + 3 * (h-1)
    omega
  obtain ⟨W,iW,eW,l,p,M,hM,hp,hcover,hvalue,hbound,hu',hcard⟩ :=
    hw.graph_squares hb (Fintype.card_fin _) hk ht (show 2 ≤ h by omega)
  have hn : Fintype.card W = n := by
    rw [hcard]
    simp only [n,cities,block,City,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,h]
  let e : Fin n ≃ W := (Fintype.equivFinOfCardEq hn).symm
  let L := fun u => l (e u)
  let P := fun u => p (e u)
  have HP (u) : P u ≤ h := hp _
  have HC (i : Fin 3) (j : ℕ) (hj : j ≤ h) : ∃ v, L v = i ∧ P v = j := by
    obtain ⟨w,hl,hp'⟩ := hcover i j hj
    exact ⟨e.symm w,by simp [L,hl],by simp [P,hp']⟩
  obtain ⟨G,hg,hc⟩ := ThetaGraph.exists_graph h L P HP HC
  have he (u v) : (G.dist u v : ℝ) = StretchRails.graphDist h l p (e u) (e v) := by
    rw [hc]
    simp [StretchRails.graphDist,L,P,ThetaMetric.dist]
  have ha' := GraphHierarchy.exact_of_squares ht e hM _ hvalue G hg he
  rw [Fintype.card_fin] at ha'
  have hbound : (ThetaSharp.hubs h P).card = block t (Fintype.card H) := by
    have heq : (ThetaSharp.hubs h P).card = StretchRails.boundaryCount h p := by
      simp only [ThetaSharp.hubs,StretchRails.boundaryCount,Finset.card_filter]
      exact Equiv.sum_comp e (fun u => if p u = 0 ∨ p u = h then 1 else (0:ℕ))
    rw [heq,hbound]
    simp only [block,City,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  have hone : 3 ≤ h := by omega
  let opt : ℝ := (n:ℝ) + h - 3
  have hv (u v : Fin n) : GraphicTour.distance G u v =
      if u = v then 0 else max 1 (ThetaMetric.dist h L P u v) := hc _ _
  have hlower (u l') (htour : IsTour u l') :
      opt ≤ pathCost (GraphicTour.distance G) u l' u := by
    have hcard' : Fintype.card (Fin n) = (ThetaSharp.hubs h P).card + 3 * (h - 1) := by
      rw [Fintype.card_fin,hbound]
      rfl
    have hbnd := ThetaSharp.graphDist_tour_lower_of_card h L P HP HC hone hcard' htour
    rw [Fintype.card_fin,Nat.cast_sub (by omega : 3 ≤ n+h),Nat.cast_add,
      Nat.cast_ofNat] at hbnd
    rw [show GraphicTour.distance G = StretchRails.graphDist h L P from
      funext fun x => funext (hv x)]
    exact hbnd
  obtain ⟨a,l',htour,hopt⟩ := ThetaUpper.exists_tour_cost h hone L P HP HC
    (fun u v hu huv hl hp' => e.injective (hu' _ _ hu huv hl hp'))
  rw [Fintype.card_fin,← show GraphicTour.distance G =
    (fun u v => if u = v then 0 else max 1 (ThetaMetric.dist h L P u v)) from
    funext fun u => funext (hv u)] at hopt
  obtain ⟨walk,hall,hcost,hbest⟩ :=
    GraphicTour.walk_optimum_of_tour hg opt hlower htour hopt
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh' : (4/3 - 1/(t : ℝ)) * n ≤ ((4*h-2 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hnpos).mp
    change (4/3 : ℝ) - ((4*h-2 : ℕ) : ℝ) / n ≤ 1 / (t : ℝ) at herr
    linarith
  refine ⟨n,h,G,h64,htn,hsize,hlog,hg,ha'.1,ha'.2,?_,?_,
    ⟨⟨a,l',htour,hopt⟩,?_⟩,⟨⟨a,walk,hall,hcost⟩,?_⟩⟩
  · apply hh'.trans
    have hh'' : 4*h-2 ≤ n+h-3 := by
      change _ ≤ block t (Fintype.card H) + 3*(h-1) + h - 3
      omega
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hh''
    rw [Nat.cast_sub (by omega : 3 ≤ n+h), Nat.cast_add,Nat.cast_ofNat] at hcast
    exact hcast
  · have hh'' : 3*h ≤ n := by
      change _ ≤ block t (Fintype.card H) + 3*(h-1)
      omega
    have hcast : 3*(h:ℝ) ≤ n := by exact_mod_cast hh''
    linarith
  · rintro _ ⟨u,v,hu,rfl⟩
    exact hlower _ _ hu
  · rintro _ ⟨u,w,hw',rfl⟩
    exact hbest w hw'

#print axioms graphic

end ThetaGap
