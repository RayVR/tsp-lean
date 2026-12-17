import PathSADrop
import ThetaBase
import ThetaGraph
import ThetaSharp
import ThetaLog

/-!
A fixed third edge specifies the endpoints of a path.
The other two paths give a graph metric, with the same value on all hub labels.
-/

namespace PathInstance
open ThetaFrame ThetaSize StandardSA StretchRails

private theorem sorted {W : Type} (s t : W) (hne : s ≠ t) {n : ℕ} (f : W ≃ Fin n) :
    ∃ g : W ≃ Fin n, g s < g t := by
  rcases lt_or_gt_of_ne (f.injective.ne hne) with h | h
  · exact ⟨f,h⟩
  · exact ⟨f.trans (Equiv.swap (f s) (f t)),by simp [h]⟩

private theorem error_bound {n d a h : ℕ} (hd : 1 ≤ d) (ha : 64 ≤ a)
    (hh : h = (d+1)*a) (hn : n = a + 2*(h-1)) (hh' : 3 ≤ h) :
    (3/2 - 1/(d:ℝ)) * (n-1) ≤ (n:ℝ) + h - 4 := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have ha' : (64:ℝ) ≤ a := by exact_mod_cast ha
  have hl : (h:ℝ) = ((d:ℝ)+1)*a := by exact_mod_cast hh
  have hx : (n:ℝ) = a + 2*((h:ℝ)-1) := by
    rw [hn,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ h)]
    norm_num
  rw [sub_mul,sub_le_comm,div_mul_eq_mul_div (1 : ℝ),le_div_iff₀ hp]
  rw [hx]
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ha')]

/-- A signed witness on two paths gives a graph with specified endpoints. -/
theorem instance_of_signed {W : Type} [Fintype W] [DecidableEq W]
    (n h d : ℕ) (lane : W → Fin 3) (pos : W → ℕ)
    (M : Finset (W × W) → ℝ) (s t : W)
    (hh : 3 ≤ h) (hcard : Fintype.card W = n)
    (hM : LiftedSubtour.Signed d M)
    (hpos : ∀ v, pos v ≤ h)
    (hcover : ∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, lane v = i ∧ pos v = j)
    (hls : lane s = 2) (hps : pos s = 0)
    (hlt : lane t = 2) (hpt : pos t = h) (hfix : M {(s, t)} = 1)
    (htwo : ∀ v, lane v = 2 → pos v = 0 ∨ pos v = h)
    (hunique : InteriorUnique h lane pos)
    (hcount : n = boundaryCount h pos + 2 * (h - 1))
    (hvalue : FractionalCuts.objective (graphDist h lane pos)
      (fun u v => M {(u, v)}) = (Fintype.card W : ℝ) + h - 1) :
    ∃ (G : SimpleGraph (Fin n)) (e : Edge (Fin n))
        (L : Fin n → Fin 3) (P : Fin n → ℕ),
      let c := fun u v => (G.dist u v : ℝ)
      G.Connected ∧
      (∀ r ≤ d, IsLeast
        {b : ℝ | ∃ y, PathSystems.SA e r y ∧ objective c (projection y) = b}
        (n - 1 : ℝ)) ∧
      (∀ k, 1 ≤ k → SubtourSquares.SubtourSOS k M →
        ∀ r, 1 ≤ r → r ≤ k + 1 →
          IsLeast {b : ℝ | ∃ y, PathSystems.SOS e r y ∧ objective c (projection y) = b}
            (n - 1 : ℝ)) ∧
      (∀ u v, c u v = graphDist h L P u v) ∧
      (∀ v, P v ≤ h) ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, L v = i ∧ P v = j) ∧
      (∀ v, L v = 2 → P v = 0 ∨ P v = h) ∧
      InteriorUnique h L P ∧
      L e.1.1 = 2 ∧ P e.1.1 = 0 ∧ L e.1.2 = 2 ∧ P e.1.2 = h ∧
      n = boundaryCount h P + 2 * (h - 1) := by
  have hne : s ≠ t := fun hst => by rw [hst, hpt] at hps; omega
  obtain ⟨g, hg⟩ := sorted s t hne (Fintype.equivFinOfCardEq hcard)
  let e : Edge (Fin n) := ⟨(g s, g t), hg⟩
  let L := fun u => lane (g.symm u)
  let P := fun u => pos (g.symm u)
  have HP (u) : P u ≤ h := hpos _
  have HC (i : Fin 3) (hi : i ≠ 2) (j : ℕ) (hj : j ≤ h) :
      ∃ v, L v = i ∧ P v = j := by
    obtain ⟨w, hw1, hw2⟩ := hcover i hi j hj
    exact ⟨g w, by simp [L, hw1], by simp [P, hw2]⟩
  have HE (u) : L u = 2 → P u = 0 ∨ P u = h := htwo _
  obtain ⟨G, hG, hc⟩ := ThetaGraph.exists_graph_two h L P HP HC HE
  let c := fun u v => (G.dist u v : ℝ)
  have heq (u v) : c u v = graphDist h lane pos (g.symm u) (g.symm v) := by
    rw [show c u v = _ from hc u v]
    simp [graphDist, L, P, ThetaMetric.dist]
  have hend : c (g s) (g t) = (h : ℝ) := by
    rw [heq, g.symm_apply_apply, g.symm_apply_apply, graphDist, if_neg hne,
      ThetaMetric.dist_same h lane pos (hls.trans hlt.symm), hps, hpt,
      Nat.dist_zero_left]
    exact max_eq_right (by exact_mod_cast (show 1 ≤ h by omega))
  have hsymm (u v) : c u v = c v u := by
    unfold c
    rw [SimpleGraph.dist_comm]
  have hone (u v) (huv : u ≠ v) : 1 ≤ c u v := by
    dsimp [c]
    exact_mod_cast (show 1 ≤ G.dist u v from hG.pos_dist_of_ne huv)
  letI : DecidableEq (Fin n) := fun a b => LinearOrder.toDecidableEq a b
  let m := SAPrismGauge.pullMoment g.symm M
  have hm : LiftedSubtour.Signed d m := SAPrismGauge.signed_comap g.symm hM
  have hmfix : m {e.1} = 1 := by
    change SAPrismGauge.pullMoment g.symm M {(g s, g t)} = 1
    rw [SAPrismGauge.pullMoment_singleton, g.symm_apply_apply,
      g.symm_apply_apply, hfix]
  have hmvalue : objective c (fun u v => m {(u, v)}) =
      (Fintype.card (Fin n) : ℝ) + c e.1.1 e.1.2 - 1 := by
    change objective (graphDist h lane pos) (fun u v => M {(u, v)}) =
      (Fintype.card W : ℝ) + h - 1 at hvalue
    have hobj := SAPrismGauge.objective_comap g.symm (graphDist h lane pos)
      (fun u v => M {(u, v)})
    have hleft : objective c (fun u v => m {(u, v)}) =
        objective (fun u v => graphDist h lane pos (g.symm u) (g.symm v))
          (fun u v => M {(g.symm u, g.symm v)}) := by
      apply congrArg₂ objective
      · funext u v
        exact heq u v
      · funext u v
        exact SAPrismGauge.pullMoment_singleton g.symm M u v
    rw [hleft, hobj, hvalue, Fintype.card_fin, hcard, show c e.1.1 e.1.2 = h from hend]
  have hopt := PathSystems.exact_of_signed e hm hmfix c hsymm hone hmvalue
  rw [Fintype.card_fin] at hopt
  have hsos : ∀ k, 1 ≤ k → SubtourSquares.SubtourSOS k M →
      ∀ r, 1 ≤ r → r ≤ k + 1 →
        IsLeast {b : ℝ | ∃ y, PathSystems.SOS e r y ∧ objective c (projection y) = b}
          (n - 1 : ℝ) := by
    intro k hk hM'
    have hm' : SubtourSquares.SubtourSOS k m :=
      SquareRelabel.subtourSOS_comap g.symm hM'
    have hsq := (PathSystems.exact_of_squares hk e hm' hmfix c hsymm hone hmvalue).1
    simpa only [Fintype.card_fin] using hsq
  refine ⟨G, e, L, P, hG, hopt, hsos, hc, HP, HC, HE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h1 h2 h3 h4
    exact g.symm.injective (hunique _ _ h1 h2 h3 h4)
  · simp [e, L, hls]
  · simp [e, P, hps]
  · simp [e, L, hlt]
  · simp [e, P, hpt]
  · have hboundary : boundaryCount h P = boundaryCount h pos := by
      simp only [boundaryCount, Finset.card_filter]
      exact Equiv.sum_comp g.symm
        (fun u => if pos u = 0 ∨ pos u = h then 1 else (0 : ℕ))
    rw [hboundary]
    exact hcount

/-- A graph with fractional value `n-1` and endpoints at distance `h`. -/
theorem instance_of_height (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n h : ℕ) (G : SimpleGraph (Fin n)) (e : Edge (Fin n))
        (L : Fin n → Fin 3) (P : Fin n → ℕ),
      let c := fun u v => (G.dist u v : ℝ)
      64 ≤ n ∧ d ≤ n ∧ n ≤ envelope d ^ envelope d ∧
      Real.log n / Real.log (Real.log n) ≤ 1080*d ∧ 3 ≤ h ∧
      (3/2 - 1/(d:ℝ)) * (n-1) ≤ (n:ℝ) + h - 4 ∧
      (n:ℝ) + h - 4 < 3/2 * (n-1) ∧
      G.Connected ∧
      (∀ r, 1 ≤ r → r ≤ d+1 →
        IsLeast {b : ℝ | ∃ y, PathSystems.SOS e r y ∧ objective c (projection y) = b}
          (n - 1 : ℝ)) ∧
      (∀ t, t ≤ d →
        IsLeast {b : ℝ | ∃ y, PathSystems.SA e t y ∧ objective c (projection y) = b}
          (n - 1 : ℝ)) ∧
      (∀ u v, c u v = graphDist h L P u v) ∧
      (∀ v, P v ≤ h) ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, L v = i ∧ P v = j) ∧
      (∀ v, L v = 2 → P v = 0 ∨ P v = h) ∧ InteriorUnique h L P ∧
      L e.1.1 = 2 ∧ P e.1.1 = 0 ∧ L e.1.2 = 2 ∧ P e.1.2 = h ∧
      n = (ThetaSharp.hubs h P).card + 2*(h-1) := by
  obtain ⟨H,iH,eH,σ,hw,hb,_,hsize,_⟩ := exists_bounded d hd
  let a := block d (Fintype.card H)
  let h := height d (Fintype.card H)
  let n := a + 2*(h-1)
  have hk : 2*(d+1) ≤ colors d := by unfold colors width; omega
  have hbig : 64 ≤ a := by
    have hs : 0 < Fintype.card H := by
      obtain ⟨x,_⟩ := Finset.card_pos.mp
        (show 0 < (tips σ Finset.univ).card by rw [hw.three]; omega)
      exact Fintype.card_pos_iff.mpr ⟨x.1⟩
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right 2 hs)
      (show 32 ≤ 2*colors d+1 by unfold colors width; omega)
  have hh : 3 ≤ h := by
    exact le_trans (by omega : 3 ≤ a) (Nat.le_mul_of_pos_left a (Nat.succ_pos _))
  have hdn : d ≤ n := by
    have h1 : d+1 ≤ h := Nat.le_mul_of_pos_right _ (by omega : 0 < a)
    omega
  have h64 : 64 ≤ n := by omega
  have hq : n ≤ envelope d ^ envelope d := by
    apply le_trans _ hsize
    change n ≤ a + 3*(h-1)
    omega
  obtain ⟨W,iW,eW,l,p,M,s,t,hM,hp,hcover,hls,hps,hlt,hpt,hf,hl,hu,hboundary,hv,hcard⟩ :=
    hw.path_squares hb (Fintype.card_fin _) hk hd (show 2 ≤ h by omega)
  have hblock : Fintype.card (City H (Fin (2*colors d+1))) = a := by
    simp only [City,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,a,block]
  have hn : Fintype.card W = n := by rw [hcard,hblock]
  have hne : s ≠ t := fun hst => by rw [hst,hpt] at hps; omega
  obtain ⟨g,hg⟩ := sorted s t hne (Fintype.equivFinOfCardEq hn)
  let e : Edge (Fin n) := ⟨(g s,g t),hg⟩
  let L := fun u => l (g.symm u)
  let P := fun u => p (g.symm u)
  have HP (u) : P u ≤ h := hp _
  have HC (i : Fin 3) (hi : i ≠ 2) (j : ℕ) (hj : j ≤ h) : ∃ v, L v = i ∧ P v = j := by
    obtain ⟨w,hw1,hw2⟩ := hcover i hi j hj
    exact ⟨g w,by simp [L,hw1],by simp [P,hw2]⟩
  have HE (u) : L u = 2 → P u = 0 ∨ P u = h := hl _
  obtain ⟨G,hG,hc⟩ := ThetaGraph.exists_graph_two h L P HP HC HE
  let c := fun u v => (G.dist u v : ℝ)
  have he (u v) : c u v = graphDist h l p (g.symm u) (g.symm v) := by
    rw [show c u v = _ from hc u v]
    simp [graphDist,L,P,ThetaMetric.dist]
  have hend : c (g s) (g t) = (h : ℝ) := by
    rw [he,g.symm_apply_apply,g.symm_apply_apply,graphDist,if_neg hne,
      ThetaMetric.dist_same h l p (hls.trans hlt.symm),hps,hpt,Nat.dist_zero_left]
    exact max_eq_right (by exact_mod_cast (show 1 ≤ h by omega))
  have hs (u v) : c u v = c v u := by
    unfold c
    rw [SimpleGraph.dist_comm]
  have hc1 (u v) (huv : u ≠ v) : 1 ≤ c u v := by
    dsimp [c]
    exact_mod_cast (show 1 ≤ G.dist u v from hG.pos_dist_of_ne huv)
  have hZ := SquareRelabel.subtourSOS_comap g.symm hM
  have hval : objective c (fun u v => SAPrismGauge.pullMoment g.symm M {(u,v)}) =
      Fintype.card (Fin n) + c e.1.1 e.1.2 - 1 := by
    have Hval := SquareRelabel.objective_comap_gauge g.symm hM (graphDist h l p) c (fun _ => 0)
      (fun u v _ => by simp [he])
    rw [hv,hn,Finset.sum_const_zero,mul_zero,add_zero] at Hval
    rw [Fintype.card_fin,show c e.1.1 e.1.2 = ↑h from hend]
    exact Hval
  have hfix : SAPrismGauge.pullMoment g.symm M {e.1} = 1 := by
    change SAPrismGauge.pullMoment g.symm M {(g s,g t)} = 1
    rw [SAPrismGauge.pullMoment_singleton,g.symm_apply_apply,g.symm_apply_apply,hf]
  have hopt := PathSystems.exact_of_squares hd e hZ hfix c hs hc1 hval
  rw [Fintype.card_fin] at hopt
  refine ⟨n,h,G,e,L,P,h64,hdn,hq,log_ratio_le_of_64 hd h64 hq,hh,?_,?_,hG,
    hopt.1,hopt.2,hc,HP,HC,HE,fun u v h1 h2 h3 h4 =>
      g.symm.injective (hu _ _ h1 h2 h3 h4),?_,?_,?_,?_,?_⟩
  · exact error_bound hd hbig rfl rfl hh
  · have hn' : 2*h ≤ n := by omega
    have h2 : 2*(h:ℝ) ≤ n := by exact_mod_cast hn'
    linarith
  · simp [e,L,hls]
  · simp [e,P,hps]
  · simp [e,L,hlt]
  · simp [e,P,hpt]
  · have hcount : (ThetaSharp.hubs h P).card = boundaryCount h p := by
      simp only [ThetaSharp.hubs,boundaryCount,Finset.card_filter]
      exact Equiv.sum_comp g.symm (fun u => if p u = 0 ∨ p u = h then 1 else (0:ℕ))
    rw [hcount,hboundary,hblock]

#print axioms instance_of_height
#print axioms instance_of_signed

end PathInstance
