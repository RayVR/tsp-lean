import StripPlane
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex

/-!
Two parallel lines give a Kalmanson order for their Euclidean distances.
-/

namespace StripGap

open List Set

noncomputable section

private theorem kalmanson_of_cross {P : Type*} [PseudoMetricSpace P]
    [NormedAddTorsor (EuclideanSpace ℝ (Fin 2)) P]
    {a b c d q : P} (hac : Wbtw ℝ a q c) (hbd : Wbtw ℝ b q d) :
    dist a b + dist c d ≤ dist a c + dist b d ∧
      dist a d + dist b c ≤ dist a c + dist b d := by
  have hac' := hac.dist_add_dist
  have hbd' := hbd.dist_add_dist
  constructor
  · have h₁ := dist_triangle a q b
    have h₂ := dist_triangle c q d
    rw [dist_comm q b] at h₁
    rw [dist_comm c q] at h₂
    linarith
  · have h₁ := dist_triangle a q d
    have h₂ := dist_triangle b q c
    linarith

private theorem lineMap_point (W : ℝ) (i : Fin 3) (a b r : ℝ) :
    AffineMap.lineMap (point W i a) (point W i b) r = point W i ((1-r)*a+r*b) := by
  ext k
  fin_cases k
  · simp [AffineMap.lineMap_apply,point]
    ring
  · simp [AffineMap.lineMap_apply,point]

private theorem same_lane_between (W : ℝ) (i : Fin 3) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    Wbtw ℝ (point W i a) (point W i b) (point W i c) := by
  by_cases hac : a = c
  · have : a = b ∧ b = c := by constructor <;> linarith
    simp [this.1,this.2]
  have haclt : a < c := lt_of_le_of_ne (hab.trans hbc) hac
  let r := (b-a)/(c-a)
  have hr : r ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hab.trans hbc))
    · dsimp [r]
      rw [div_le_one (by linarith)]
      linarith
  have heq : point W i b = AffineMap.lineMap (point W i a) (point W i c) r := by
    have hs : (1-r)*a+r*c = b := by
      dsimp [r]
      field_simp [ne_of_gt (sub_pos.mpr haclt)]
      ring
    rw [lineMap_point,hs]
  rw [heq,wbtw_lineMap_iff]
  exact Or.inr hr

private theorem opposite_lane_cross {W a b c d : ℝ}
    (hab : a ≤ b) (hdc : d ≤ c) :
    ∃ q,
      Wbtw ℝ (point W 0 a) q (point W 1 c) ∧
      Wbtw ℝ (point W 0 b) q (point W 1 d) := by
  let A := b-a
  let B := c-d
  by_cases hz : A+B = 0
  · have hA : A = 0 := by dsimp [A,B] at *; nlinarith
    have hB : B = 0 := by dsimp [A,B] at *; nlinarith
    have hab' : a = b := by dsimp [A] at hA; linarith
    have hcd' : c = d := by dsimp [B] at hB; linarith
    exact ⟨point W 0 a,by simp [hab',hcd']⟩
  · have hden : 0 < A+B := by
      have hn : 0 ≤ A+B := by dsimp [A,B]; linarith
      exact lt_of_le_of_ne hn (Ne.symm hz)
    let r := A/(A+B)
    have hr : r ∈ Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg (by dsimp [A]; linarith) hden.le
      · rw [div_le_one hden]
        dsimp [B]
        linarith
    let q := AffineMap.lineMap (point W 0 a) (point W 1 c) r
    have heq : q = AffineMap.lineMap (point W 0 b) (point W 1 d) r := by
      ext k
      fin_cases k
      · simp [q,AffineMap.lineMap_apply,point,r,A,B]
        field_simp
        ring
      · simp [q,AffineMap.lineMap_apply,point]
    refine ⟨q,?_,?_⟩
    · change Wbtw ℝ (point W 0 a)
        (AffineMap.lineMap (point W 0 a) (point W 1 c) r) (point W 1 c)
      exact wbtw_lineMap_iff.mpr (Or.inr hr)
    · rw [heq,wbtw_lineMap_iff]
      exact Or.inr hr

private def orderKey {n : ℕ} (l : Fin n → Fin 3) (x : Fin n → ℝ) (v : Fin n) :
    ℕ ×ₗ ℝ := toLex ((l v).val, if l v = 0 then x v else -x v)

/-- Two parallel lines have a Kalmanson order. -/
theorem kalmanson {n : ℕ} {W : ℝ} (_hw : 0 < W) (l : Fin n → Fin 3) (x : Fin n → ℝ)
    (hl : ∀ v, l v ≠ 2) :
    let D := fun u v => dist (point W (l u) (x u)) (point W (l v) (x v))
    ∃ p : List (Fin n), p.Perm (List.finRange n) ∧
      ∀ a b c d, [a,b,c,d].Sublist p →
        D a b + D c d ≤ D a c + D b d ∧
        D a d + D b c ≤ D a c + D b d := by
  set_option maxHeartbeats 1000000 in
  intro D
  let key := orderKey l x
  let r := fun u v => key u ≤ key v
  letI : IsTotal (Fin n) r := ⟨fun a b => le_total (key a) (key b)⟩
  letI : IsTrans (Fin n) r := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  let p := (List.finRange n).insertionSort r
  have hpperm : p.Perm (List.finRange n) := List.perm_insertionSort _ _
  have hsorted : p.Pairwise r := List.sorted_insertionSort _ _
  refine ⟨p,hpperm,?_⟩
  intro a b c d hsub
  have hfour := hsorted.sublist hsub
  have hab : key a ≤ key b := (List.pairwise_cons.mp hfour).1 b (by simp)
  have htail := (List.pairwise_cons.mp hfour).2
  have hbc : key b ≤ key c := (List.pairwise_cons.mp htail).1 c (by simp)
  have htail' := (List.pairwise_cons.mp htail).2
  have hcd : key c ≤ key d := (List.pairwise_cons.mp htail').1 d (by simp)
  have hrow (v : Fin n) : l v = 0 ∨ l v = 1 := by
    have hv := (l v).isLt
    have hval : (l v).val = 0 ∨ (l v).val = 1 := by
      have hn := hl v
      omega
    exact hval.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  have habv : (l a).val ≤ (l b).val :=
    (Prod.Lex.toLex_le_toLex'.mp hab).1
  have hbcv : (l b).val ≤ (l c).val :=
    (Prod.Lex.toLex_le_toLex'.mp hbc).1
  have hcdv : (l c).val ≤ (l d).val :=
    (Prod.Lex.toLex_le_toLex'.mp hcd).1
  rcases hrow a with ha | ha <;> rcases hrow b with hb | hb <;>
    rcases hrow c with hc | hc <;> rcases hrow d with hd | hd
  all_goals try {simp [ha,hb,hc,hd] at habv hbcv hcdv}
  · have habx : x a ≤ x b := by
      simpa [key,orderKey,ha,hb,Prod.Lex.toLex_le_toLex'] using hab
    have hbcx : x b ≤ x c := by
      simpa [key,orderKey,hb,hc,Prod.Lex.toLex_le_toLex'] using hbc
    have hac := same_lane_between W 0 habx hbcx
    simpa [D,ha,hb,hc,hd] using
      (kalmanson_of_cross hac
        (show Wbtw ℝ (point W 0 (x b)) (point W 0 (x b)) (point W 0 (x d)) by simp))
  · have habx : x a ≤ x b := by
      simpa [key,orderKey,ha,hb,Prod.Lex.toLex_le_toLex'] using hab
    have hbcx : x b ≤ x c := by
      simpa [key,orderKey,hb,hc,Prod.Lex.toLex_le_toLex'] using hbc
    have hac := same_lane_between W 0 habx hbcx
    simpa [D,ha,hb,hc,hd] using
      (kalmanson_of_cross hac
        (show Wbtw ℝ (point W 0 (x b)) (point W 0 (x b)) (point W 1 (x d)) by simp))
  · have habx : x a ≤ x b := by
      simpa [key,orderKey,ha,hb,Prod.Lex.toLex_le_toLex'] using hab
    have hdcx : x d ≤ x c := by
      simpa [key,orderKey,hc,hd,Prod.Lex.toLex_le_toLex'] using hcd
    obtain ⟨q,hac,hbd⟩ := opposite_lane_cross habx hdcx
    simpa [D,ha,hb,hc,hd] using (kalmanson_of_cross hac hbd)
  · have hcbx : x c ≤ x b := by
      simpa [key,orderKey,hb,hc,Prod.Lex.toLex_le_toLex'] using hbc
    have hdcx : x d ≤ x c := by
      simpa [key,orderKey,hc,hd,Prod.Lex.toLex_le_toLex'] using hcd
    have hbd := same_lane_between W 1 hdcx hcbx
    simpa [D,ha,hb,hc,hd] using
      (kalmanson_of_cross
        (show Wbtw ℝ (point W 0 (x a)) (point W 1 (x c)) (point W 1 (x c)) by simp)
        hbd.symm)
  · have hbax : x b ≤ x a := by
      simpa [key,orderKey,ha,hb,Prod.Lex.toLex_le_toLex'] using hab
    have hcbx : x c ≤ x b := by
      simpa [key,orderKey,hb,hc,Prod.Lex.toLex_le_toLex'] using hbc
    have hac := same_lane_between W 1 hcbx hbax
    simpa [D,ha,hb,hc,hd] using
      (kalmanson_of_cross hac.symm
        (show Wbtw ℝ (point W 1 (x b)) (point W 1 (x b)) (point W 1 (x d)) by simp))

#print axioms kalmanson

end

end StripGap
