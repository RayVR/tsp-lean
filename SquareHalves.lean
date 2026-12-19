import SquareAdjust
import SquareFreedom

/-!
# Two smaller square points with a specified midpoint

A change of one half changes all four half edges of a square to integral edges.
The two signs give the same set of surviving squares.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {x : V → V → ℝ}

theorem Frame.fixed (h : Frame v x) (t : I → ℝ) {a b : V} (hf : x a b ≠ 1 / 2) :
    adjust v x t a b = x a b := by
  apply adjust_other
  rintro i p (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hf (h.half i p)
  · exact hf ((h.feasible.symm _ _).trans (h.half i p))

theorem Frame.midpoint (h : Frame v x) (t : I → ℝ) :
    (1 / 2 : ℝ) • adjust v x t + (1 / 2 : ℝ) • adjust v x (-t) = x := by
  funext a b
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : ∃ i p, (a = v (i,p) ∧ b = v (i,next p)) ∨ (b = v (i,p) ∧ a = v (i,next p))
  · have ha (i : I) (p : Bool × Bool) :
        1 / 2 * adjust v x t (v (i,p)) (v (i,next p)) +
        1 / 2 * adjust v x (-t) (v (i,p)) (v (i,next p)) = x (v (i,p)) (v (i,next p)) := by
      rw [adjust_half h, adjust_half h,h.half,Pi.neg_apply]
      split <;> ring
    obtain ⟨i,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := he
    · exact ha i p
    · rw [adjust_symm h,adjust_symm h (-t),h.feasible.symm]
      exact ha i p
  simp only [not_exists] at he
  rw [adjust_other t a b he,adjust_other (-t) a b he]
  ring

theorem Frame.restrict (h : Frame v x) {t : I → ℝ}
    (hy : SubtourFeasible (adjust v x t)) (P : I → Prop) (hp : ∀ i, P i ↔ t i = 0) :
    Frame (fun p : {i : I // P i} × Bool × Bool => v (p.1.val,p.2)) (adjust v x t) := by
  refine ⟨hy,?_,?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ he
    obtain ⟨hij,hpq⟩ := Prod.mk.inj (h.injective he)
    exact Prod.ext (Subtype.ext hij) hpq
  · intro i p
    rw [adjust_half h,(hp i).mp i.property]
    simp

theorem Frame.frac_after (h : Frame v x) {t : I → ℝ} {a b : V}
    (ha : 0 < adjust v x t a b) (hb : adjust v x t a b < 1) :
    0 < x a b ∧ x a b < 1 := by
  by_cases he : x a b = 1/2
  · norm_num [he]
  rw [h.fixed t he] at ha hb
  exact ⟨ha,hb⟩

theorem Frame.remains (h : Frame v x) {t : I → ℝ} (ht : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1)
    {i : I} {p : Bool × Bool} (h0 : 0 < adjust v x t (v (i,p)) (v (i,next p)))
    (h1 : adjust v x t (v (i,p)) (v (i,next p)) < 1) : t i = 0 := by
  rw [adjust_half h] at h0 h1
  rcases ht i with h0' | h1' | h1'
  · exact h0'
  all_goals rw [h1'] at h0 h1; split at h0 <;> simp_all <;> linarith

theorem Frame.adjust_both (h : Frame v x) {t : I → ℝ}
    (hc : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1)
    (hf : ∀ f, PathSubtour.Nonconstant f →
        |∑ i, t i * shift (view v f i)| ≤ price x f - 2) :
    SubtourFeasible (adjust v x t) ∧ SubtourFeasible (adjust v x (-t)) := by
  have hb (l) : |t l| ≤ 1 := by
    rcases hc l with he | he | he <;> simp [he]
  have hy : SubtourFeasible (adjust v x t) := by
    apply adjust_feasible h t hb
    intro f hne
    rw [adjust_price]
    change 2 ≤ price x f + ∑ l, t l * shift (view v f l)
    linarith [(abs_le.mp (hf f hne)).1]
  have hz : SubtourFeasible (adjust v x (-t)) := by
    apply adjust_feasible h (-t) (fun l => by simpa using hb l)
    intro f hne
    rw [adjust_price]
    change 2 ≤ price x f + ∑ l, (-t) l * shift (view v f l)
    simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]
    linarith [(abs_le.mp (hf f hne)).2]
  exact ⟨hy,hz⟩

private theorem Point.smaller (h : Point v x) {t : I → ℝ} (ht : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1)
    (hy : SubtourFeasible (adjust v x t)) (P : I → Prop) (hp : ∀ i, P i ↔ t i = 0) :
    Point (fun p : {i : I // P i} × Bool × Bool => v (p.1.val,p.2)) (adjust v x t) := by
  refine ⟨h.restrict hy P hp,?_⟩
  intro a b ha hb
  obtain ⟨ha',hb'⟩ := h.frac_after ha hb
  obtain ⟨i,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h.support a b ha' hb'
  · exact ⟨⟨i,(hp i).mpr (h.remains ht ha hb)⟩,p,.inl ⟨rfl,rfl⟩⟩
  · rw [hy.symm] at ha hb
    exact ⟨⟨i,(hp i).mpr (h.remains ht ha hb)⟩,p,.inr ⟨rfl,rfl⟩⟩

variable [DecidableEq I]

theorem Point.halve (h : Point v x)
    (ht : ¬ TwoPartners v x) :
    ∃ (J : Type) (_ : Fintype J) (w : J × Bool × Bool → V) (y z : V → V → ℝ),
      Fintype.card J < Fintype.card I ∧ Point w y ∧ Point w z ∧
      (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x ∧ y ≠ x ∧
      ∀ a b, x a b ≠ 1 / 2 → y a b = x a b ∧ z a b = x a b := by
  classical
  obtain ⟨t,hc,⟨i,hi⟩,hf⟩ := h.freedom ht
  obtain ⟨hy,hz⟩ := h.adjust_both hc hf
  refine ⟨{l // t l = 0},inferInstance,_,_,_,Fintype.card_subtype_lt hi,h.smaller hc hy _ (fun _ => Iff.rfl),
    ?_,h.midpoint t,?_,fun a b hab => ⟨h.fixed t hab,h.fixed (-t) hab⟩⟩
  · have hc' (l) : (-t) l = 0 ∨ (-t) l = 1 ∨ (-t) l = -1 := by
      rcases hc l with he | he | he <;> simp [he]
    exact h.smaller hc' hz (fun i => t i = 0) (fun _ => by simp)
  · intro he
    have hi' := congrFun (congrFun he (v (i,false,true))) (v (i,next (false,true)))
    rw [adjust_half h.toFrame,h.half] at hi'
    norm_num at hi'
    exact hi (by linarith)

#print axioms Point.halve

end
end SquareAxes
