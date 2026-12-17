import StripRelabel
import PathProjection

/-!
Two stretched rails give one fractional path matrix at all supported levels.
-/

namespace StripPathGap

open Finset StandardSA StretchRails

/-- The endpoint rail becomes the first stretched rail. -/
private def collapseLane (i : Fin 3) : Fin 3 := if i = 2 then 0 else i

private theorem dist_pos_zero {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hp : ∀ v, pos v ≤ h) {u v : V} (hu : pos u = 0) :
    ThetaMetric.dist h lane pos u v = (pos v : ℝ) := by
  unfold ThetaMetric.dist
  split
  · rw [hu,Nat.dist_zero_left]
  · rw [hu]
    simp only [Nat.cast_zero,zero_add,sub_zero]
    rw [min_eq_left]
    have hv : (pos v : ℝ) ≤ h := by exact_mod_cast hp v
    linarith

private theorem dist_pos_top {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hp : ∀ v, pos v ≤ h) {u v : V} (hu : pos u = h) :
    ThetaMetric.dist h lane pos u v = ((h-pos v : ℕ) : ℝ) := by
  unfold ThetaMetric.dist
  split
  · rw [hu,Nat.dist_comm h (pos v),Nat.dist_eq_sub_of_le (hp v),
      Nat.cast_sub (hp v)]
  · rw [hu,Nat.cast_sub (hp v)]
    rw [min_eq_right]
    · ring
    · have hv : (pos v : ℝ) ≤ h := by exact_mod_cast hp v
      linarith

/-- Two stretched rails give a relabeled path witness with fixed endpoints. -/
theorem frame (n t : ℕ) (hn : 44*t+58 ≤ n) :
    ∃ (h : ℕ) (l : Fin n → Fin 3) (p : Fin n → ℕ)
        (e : Edge (Fin n)) (x : Fin n → Fin n → ℝ),
      3 ≤ h ∧ n = boundaryCount h p + 2*(h-1) ∧ boundaryCount h p ≤ 44*t+55 ∧
      (∀ v, p v ≤ h) ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ j, j ≤ h → ∃ v, l v = i ∧ p v = j) ∧
      (∀ v, l v ≠ 2) ∧ InteriorUnique h l p ∧
      l e.1.1 = 0 ∧ p e.1.1 = 0 ∧ l e.1.2 = 0 ∧ p e.1.2 = h ∧
      FractionalCuts.SubtourFeasible x ∧ x e.1.1 e.1.2 = 1 ∧
      FractionalCuts.objective (graphDist h l p) x =
        (n : ℝ) + graphDist h l p e.1.1 e.1.2 - 1 ∧
      ∀ (c : Fin n → Fin n → ℝ), (∀ u v, c u v = c v u) →
        ∃ z : Fin n → Fin n → ℝ,
          FractionalCuts.objective c z =
            FractionalCuts.objective c x - c e.1.1 e.1.2 ∧
          (∀ j, j ≤ t → ∃ y, PathSystems.SA e j y ∧ projection y = z) ∧
          (∀ d : ℕ, 1 ≤ d → 4*(97*d+22)^2+5*(97*d+22) ≤ t →
            ∀ r, 1 ≤ r → r ≤ d+1 →
              ∃ y, PathSystems.SOS e r y ∧ projection y = z) := by
  let h := (n - (44*t+54))/2 + 1
  have hh : 3 ≤ h := by unfold h; omega
  obtain ⟨V,iV,eV,L,P,M,s,u,hcard,hM,hsq,hp,hcover,hu,hends,hcount,_,hval⟩ :=
    TerminalChains.signed_stretch n h t false hh (by simp; unfold h; omega)
  obtain ⟨hLs,hPs,hLu,hPu,hfix,honly⟩ := hends rfl
  simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hcount hval
  have hsu : s ≠ u := fun hEq => by subst u; omega
  let f : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let zero : Fin n := ⟨0,by omega⟩
  let g : Fin n ≃ V := (Equiv.swap zero (f.symm s)).trans f
  have hg0 : g zero = s := by simp [g]
  let q : Fin n := g.symm u
  have hq0 : q ≠ zero := by
    intro hEq
    have : u = s := by rw [← g.apply_symm_apply u,show g q = s by rw [hEq,hg0]]
    exact hsu this.symm
  have hzeroq : zero < q := by
    change 0 < q.val
    have hne : q.val ≠ 0 := fun hEq => hq0 (Fin.ext hEq)
    omega
  let e : Edge (Fin n) := ⟨(zero,q),hzeroq⟩
  let l := fun v => collapseLane (L (g v))
  let p := fun v => P (g v)
  let m := SAPrismGauge.pullMoment g M
  let x := fun a b => m {(a,b)}
  have ha := SAPrismGauge.signed_comap g hM
  have hgu : g q = u := g.apply_symm_apply u
  have hedge : m {e.1} = 1 := by
    change SAPrismGauge.pullMoment g M {(zero,q)} = 1
    rw [SAPrismGauge.pullMoment_singleton,hg0,hgu,hfix]
  have hb : boundaryCount h p = boundaryCount h P := by
    unfold boundaryCount
    simpa only [sum_boole] using
      g.sum_comp (fun v => if P v = 0 ∨ P v = h then 1 else 0 : V → ℕ)
  refine ⟨h,l,p,e,x,hh,by rw [hb,hcount],?_,fun v => hp _,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_⟩
  · rw [hb]
    unfold h at *
    omega
  · intro i hi j hj
    obtain ⟨v,hLv,hPv⟩ := hcover i (Or.inl hi) j hj
    exact ⟨g.symm v,by simp [l,collapseLane,hLv,hi],by simp [p,hPv]⟩
  · intro v
    simp only [l,collapseLane]
    split
    · exact (by decide)
    · assumption
  · intro a b hpa hpb hl hp'
    have hLa : L (g a) ≠ 2 := by
      intro hEq
      rcases honly (g a) hEq with hEq | hEq <;> simp [p,hEq] at hpa hpb
    have hLb : L (g b) ≠ 2 := by
      intro hEq
      rcases honly (g b) hEq with hEq | hEq
      · have : p a = 0 := hp'.trans (by simpa [p] using hEq)
        omega
      · have : p a = h := hp'.trans (by simpa [p] using hEq)
        omega
    exact g.injective (hu _ _ hpa hpb (by simpa [l,collapseLane,hLa,hLb] using hl) hp')
  · simp [e,l,hg0,collapseLane,hLs]
  · simpa [e,p,hg0] using hPs
  · simp [e,l,hgu,collapseLane,hLu]
  · simpa [e,p,hgu] using hPu
  · letI : DecidableEq (Fin n) := fun a b => LinearOrder.toDecidableEq a b
    convert ha.projection using 1
  · exact hedge
  · have hdist (a b : Fin n) :
        ThetaMetric.dist h l p a b = ThetaMetric.dist h L P (g a) (g b) := by
      by_cases ha2 : L (g a) = 2
      · rcases honly (g a) ha2 with ha0 | hah
        · rw [dist_pos_zero h _ p (fun v => hp _) (by simpa [p] using ha0),
            dist_pos_zero h _ P hp ha0]
        · rw [dist_pos_top h _ p (fun v => hp _) (by simpa [p] using hah),
            dist_pos_top h _ P hp hah]
      · by_cases hb2 : L (g b) = 2
        · rcases honly (g b) hb2 with hb0 | hbh
          · rw [ThetaMetric.dist_symm h l p,ThetaMetric.dist_symm h L P,
              dist_pos_zero h _ p (fun v => hp _) (by simpa [p] using hb0),
              dist_pos_zero h _ P hp hb0]
          · rw [ThetaMetric.dist_symm h l p,ThetaMetric.dist_symm h L P,
              dist_pos_top h _ p (fun v => hp _) (by simpa [p] using hbh),
              dist_pos_top h _ P hp hbh]
        · simp [ThetaMetric.dist,l,p,collapseLane,ha2,hb2]
    have hc : graphDist h l p = fun a b => graphDist h L P (g a) (g b) := by
      funext a b
      unfold graphDist
      by_cases hab : a = b
      · subst b
        simp
      · rw [if_neg hab,if_neg (g.injective.ne hab),hdist]
    have hedgedist : graphDist h l p e.1.1 e.1.2 = (h : ℝ) := by
      simp only [e]
      rw [hc]
      change graphDist h L P (g zero) (g q) = (h : ℝ)
      rw [hg0,hgu,graphDist,if_neg hsu,ThetaMetric.dist_same h L P
        (hLs.trans hLu.symm),hPs,hPu,Nat.dist_zero_left]
      exact max_eq_right (by exact_mod_cast (show 1 ≤ h by omega))
    rw [hedgedist]
    change FractionalCuts.objective _ _ = (n : ℝ) + (h : ℝ) - 1
    have hx : x = fun a b => M {(g a,g b)} := by
      funext a b
      exact SAPrismGauge.pullMoment_singleton g M a b
    rw [hx]
    calc
      _ = FractionalCuts.objective (fun a b => graphDist h L P (g a) (g b))
          (fun a b => M {(g a,g b)}) := by rw [hc]
      _ = FractionalCuts.objective (graphDist h L P) (fun a b => M {(a,b)}) :=
        SAPrismGauge.objective_comap g (graphDist h L P) (fun a b => M {(a,b)})
      _ = _ := by rw [hval,← hcard]; ring
  · intro c hsymm
    obtain ⟨z,hz,hsa,hsos⟩ := PathSystems.path_matrix e ha hedge c hsymm
    refine ⟨z,hz,hsa,?_⟩
    intro d hd hdt r hr hrd
    exact hsos d hd (SquareRelabel.subtourSOS_comap g (hsq d hdt)) r hr hrd

#print axioms frame

end StripPathGap
