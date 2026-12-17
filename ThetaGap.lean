import ThetaBase
import ThetaSharp
import ThetaUpper
import GraphicTour
import ThetaGraph
import GraphHierarchy
import ThetaLog

/-!
Three paths give connected unweighted graphs with the correct fractional cost `n`.
The ratio of tour cost to fractional cost has lower bound `4/3 - 1/t`.
The bound holds through level `t+1` for sums of squares and level `t` for Sherali–Adams.
-/

namespace ThetaGap
open ThetaFrame ThetaSize TSPRealTours StandardSA

private theorem tour_optima {n h : ℕ} (G : SimpleGraph (Fin n))
    (L : Fin n → Fin 3) (P : Fin n → ℕ) (hh : 3 ≤ h) (hG : G.Connected)
    (hc : ∀ u v, GraphicTour.distance G u v = StretchRails.graphDist h L P u v)
    (hp : ∀ v, P v ≤ h)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, L v = i ∧ P v = j)
    (hu : StretchRails.InteriorUnique h L P)
    (hsize : n = StretchRails.boundaryCount h P + 3 * (h - 1)) :
    IsLeast {b : ℝ | ∃ a l, IsTour a l ∧
      pathCost (GraphicTour.distance G) a l a = b} ((n : ℝ) + h - 3) ∧
    IsLeast {b : ℝ | ∃ (a : Fin n) (w : G.Walk a a),
      (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} ((n : ℝ) + h - 3) := by
  have hhubs : (ThetaSharp.hubs h P).card = StretchRails.boundaryCount h P := by
    rfl
  have hcard : Fintype.card (Fin n) = (ThetaSharp.hubs h P).card + 3 * (h - 1) := by
    rw [Fintype.card_fin, hhubs, ← hsize]
  let opt : ℝ := (n : ℝ) + h - 3
  have hlower (u l) (htour : IsTour u l) :
      opt ≤ pathCost (GraphicTour.distance G) u l u := by
    have hbnd := ThetaSharp.graphDist_tour_lower_of_card h L P hp hcover hh hcard htour
    rw [Fintype.card_fin, Nat.cast_sub (by omega : 3 ≤ n + h), Nat.cast_add,
      Nat.cast_ofNat] at hbnd
    rw [show GraphicTour.distance G = StretchRails.graphDist h L P from
      funext fun x => funext (hc x)]
    exact hbnd
  obtain ⟨a, l, htour, hopt⟩ := ThetaUpper.exists_tour_cost h hh L P hp hcover hu
  have hv : GraphicTour.distance G =
      (fun u v => if u = v then 0 else max 1 (ThetaMetric.dist h L P u v)) := by
    funext u v
    simpa [StretchRails.graphDist] using hc u v
  rw [Fintype.card_fin, ← hv] at hopt
  obtain ⟨walk, hall, hcost, hbest⟩ :=
    GraphicTour.walk_optimum_of_tour hG opt hlower htour hopt
  refine ⟨⟨⟨a, l, htour, hopt⟩, ?_⟩, ⟨⟨a, walk, hall, hcost⟩, ?_⟩⟩
  · rintro _ ⟨u, v, hu, rfl⟩
    exact hlower _ _ hu
  · rintro _ ⟨u, w, hw, rfl⟩
    exact hbest w hw

/-- A signed three-rail witness gives the correct graph gap at each lower SA level. -/
theorem graphic_of_signed {W : Type} [Fintype W] [DecidableEq W]
    (n h d : ℕ) (lane : W → Fin 3) (pos : W → ℕ)
    (M : Finset (W × W) → ℝ) (hh : 3 ≤ h) (hcard : Fintype.card W = n)
    (hM : LiftedSubtour.Signed d M) (hp : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, ∀ j, j ≤ h → ∃ v, lane v = i ∧ pos v = j)
    (hu : StretchRails.InteriorUnique h lane pos)
    (hcount : n = StretchRails.boundaryCount h pos + 3 * (h - 1))
    (hvalue : FractionalCuts.objective (StretchRails.graphDist h lane pos)
      (fun u v => M {(u, v)}) = Fintype.card W) :
    ∃ G : SimpleGraph (Fin n),
      let c := fun u v => (G.dist u v : ℝ)
      G.Connected ∧
      (∀ t ≤ d, IsLeast
        {b : ℝ | ∃ y, Feasible t y ∧ objective c (projection y) = b} (n : ℝ)) ∧
      (∀ q, 1 ≤ q → SubtourSquares.SubtourSOS q M →
        ∀ r, 1 ≤ r → r ≤ q + 1 →
          IsLeast {b : ℝ | ∃ y, StandardSOS.Feasible r y ∧
            objective c (projection y) = b} (n : ℝ)) ∧
      IsLeast {b : ℝ | ∃ a l, IsTour a l ∧ pathCost c a l a = b}
        ((n : ℝ) + h - 3) ∧
      IsLeast {b : ℝ | ∃ (a : Fin n) (w : G.Walk a a),
        (∀ v, v ∈ w.support) ∧ (w.length : ℝ) = b} ((n : ℝ) + h - 3) := by
  let e : Fin n ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let L := fun u => lane (e u)
  let P := fun u => pos (e u)
  have hP (u) : P u ≤ h := hp _
  have hC (i : Fin 3) (j : ℕ) (hj : j ≤ h) : ∃ v, L v = i ∧ P v = j := by
    obtain ⟨w, hwL, hwP⟩ := hcover i j hj
    exact ⟨e.symm w, by simp [L, hwL], by simp [P, hwP]⟩
  obtain ⟨G, hG, hc⟩ := ThetaGraph.exists_graph h L P hP hC
  let cost : Fin n → Fin n → ℝ := fun u v => (G.dist u v : ℝ)
  let baseCost := StretchRails.graphDist h lane pos
  have he (u v : Fin n) : cost u v = baseCost (e u) (e v) := by
    dsimp only [cost, baseCost]
    rw [hc]
    simp [L, P, StretchRails.graphDist, ThetaMetric.dist]
  have hSA : ∀ t ≤ d, IsLeast
      {b : ℝ | ∃ y, Feasible t y ∧ objective cost (projection y) = b} (n : ℝ) := by
    letI : DecidableEq (Fin n) := fun a b => LinearOrder.toDecidableEq a b
    let m := SAPrismGauge.pullMoment e M
    have hm : LiftedSubtour.Signed d m := SAPrismGauge.signed_comap e hM
    have hobj : objective cost (fun u v => m {(u, v)}) = (n : ℝ) := by
      have hcostEq : cost = fun u v => baseCost (e u) (e v) :=
        funext fun u => funext (he u)
      have hmomentEq : (fun u v => m {(u, v)}) = fun u v => M {(e u, e v)} := by
        funext u v
        exact SAPrismGauge.pullMoment_singleton e M u v
      rw [hcostEq, hmomentEq]
      calc
        objective (fun u v => baseCost (e u) (e v)) (fun u v => M {(e u, e v)}) =
            objective baseCost (fun u v => M {(u, v)}) :=
          SAPrismGauge.objective_comap e baseCost (fun u v => M {(u, v)})
        _ = (n : ℝ) := by
          simpa only [StandardSA.objective, FractionalCuts.objective, hcard] using hvalue
    intro t ht
    have hmt := hm.mono ht
    let y := ofOrdered t m
    refine ⟨⟨y, of_signed hmt, ?_⟩, ?_⟩
    · rw [objective_ofOrdered hmt]
      exact hobj
    · rintro _ ⟨z, hz, rfl⟩
      simpa only [Fintype.card_fin] using GraphHierarchy.lower cost (fun u v huv => by
        dsimp only [cost]
        exact_mod_cast hG.pos_dist_of_ne huv) hz
  have hu' : StretchRails.InteriorUnique h L P := by
    intro u v huV huv hL hPos
    exact e.injective (hu _ _ huV huv hL hPos)
  have hboundary : StretchRails.boundaryCount h P =
      StretchRails.boundaryCount h pos := by
    simp only [StretchRails.boundaryCount, Finset.card_filter]
    exact Equiv.sum_comp e (fun u => if pos u = 0 ∨ pos u = h then 1 else (0 : ℕ))
  have hsize : n = StretchRails.boundaryCount h P + 3 * (h - 1) := by
    rw [hboundary]
    exact hcount
  have hcost (u v : Fin n) : GraphicTour.distance G u v =
      StretchRails.graphDist h L P u v := by
    exact hc u v
  have hSOS : ∀ q, 1 ≤ q → SubtourSquares.SubtourSOS q M →
      ∀ r, 1 ≤ r → r ≤ q + 1 →
        IsLeast {b : ℝ | ∃ y, StandardSOS.Feasible r y ∧
          objective cost (projection y) = b} (n : ℝ) := by
    intro q hq hMq
    have hexact := GraphHierarchy.exact_of_squares hq e hMq baseCost hvalue G hG he
    simpa only [Fintype.card_fin] using hexact.1
  have hopt := tour_optima G L P hh hG hcost hP hC hu' hsize
  exact ⟨G, hG, hSA, hSOS, hopt.1, hopt.2⟩

/-- An infinite family has a ratio with limit four thirds as its level increases. -/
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
  have huL : StretchRails.InteriorUnique h L P := by
    intro u v huV huv hL hPos
    exact e.injective (hu' _ _ huV huv hL hPos)
  have hbP : StretchRails.boundaryCount h P = block t (Fintype.card H) := by
    rw [← show (ThetaSharp.hubs h P).card = StretchRails.boundaryCount h P from rfl,
      hbound]
  have hgeomSize : n = StretchRails.boundaryCount h P + 3 * (h - 1) := by
    change block t (Fintype.card H) + 3 * (h - 1) = _
    rw [hbP]
  have hcost (u v : Fin n) : GraphicTour.distance G u v =
      StretchRails.graphDist h L P u v := hc u v
  have hoptima := tour_optima G L P hone hg hcost HP HC huL hgeomSize
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh' : (4/3 - 1/(t : ℝ)) * n ≤ ((4*h-2 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hnpos).mp
    change (4/3 : ℝ) - ((4*h-2 : ℕ) : ℝ) / n ≤ 1 / (t : ℝ) at herr
    linarith
  refine ⟨n,h,G,h64,htn,hsize,hlog,hg,ha'.1,ha'.2,?_,?_,hoptima.1,hoptima.2⟩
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

#print axioms graphic_of_signed
#print axioms graphic

end ThetaGap
