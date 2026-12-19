import MixedFreedom
import SquareClasses

/-!
# Common axes for series classes with triangles

A tight cut through only one square can give its axis.
A cut with two partners then determines the axis of the second square.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

def Terminal (v : I × Bool × Bool → V) (t : T × Fin 3 → V) (x : V → V → ℝ)
    (i : I) (d : Bool) : Prop :=
  ∃ g : V → Bool, price x g = 2 ∧ Along (view v g i) d ∧
    (∀ j, j ≠ i → ∀ p q, view v g j p = view v g j q) ∧
    (∀ j p q, g (t (j,p)) = g (t (j,q))) ∧
    ∃ u w, 1 ≤ x u w ∧ g u ≠ g w ∧ ∀ a b, 1 ≤ x a b → g a ≠ g b →
      (a = u ∧ b = w) ∨ (a = w ∧ b = u)

variable [DecidableEq I]

private theorem Terminal.axis (h : Frame v x) {i j : I} {d e r : Bool}
    (ht : Terminal v t x i d) (hp : Pair v x i j e r) : e = d := by
  obtain ⟨hij,f,hf,hfi,hfj⟩ := hp
  obtain ⟨g,hg,hgi,hgj,_⟩ := ht
  by_contra he
  have hed : d = !e := by cases d <;> cases e <;> simp_all
  subst d
  have hl := h.opposite_bound hij hf hfi hfj hgi (fun _ => view v g j (false,false))
    (fun p => hgj j hij.symm p _)
  have hn : 0 ≤ share (view v g j) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => fee_nonneg _ _ _)
  linarith

private theorem Frame.other_axis (h : Frame v x) {i j : I} {d e b : Bool}
    (hp : Pair v x i j d e) (hq : Pair v x i j d b) : b = e := by
  obtain ⟨_,f,hf,hfi,hfj⟩ := hq
  by_contra he
  have heb : b = !e := by cases b <;> cases e <;> simp_all
  subst b
  linarith [h.change_one_axis hp.swap hfj hfi]

private theorem Frame.axis_from_neighbor (h : Frame v x) {i j : I}
    (hp : Partner v x i j) {r : Bool} (ht : Terminal v t x j r) :
    ∃ d, ∀ k a b, Pair v x i k a b → a = d := by
  obtain ⟨d,e,hp⟩ := hp
  refine ⟨d,?_⟩
  intro k a b hq
  by_cases he : j = k
  · subst k
    have hc := (ht.axis h hq.swap).trans (ht.axis h hp.swap).symm
    subst b
    exact h.other_axis hp.swap hq.swap
  exact h.axis_agreement he hp hq

theorem Frame.mixed_axes (h : Frame v x) (hr : Rigid v x)
    (ht : ∀ i, Pinned v x i → ∃ d, Terminal v t x i d) :
    ∃ a : I → Bool, (∀ i j d e, Pair v x i j d e → d = a i ∧ e = a j) ∧
      ∀ i, Pinned v x i → Terminal v t x i (a i) := by
  have ha (i : I) : ∃ d, (∀ j a b, Pair v x i j a b → a = d) ∧
      (Pinned v x i → Terminal v t x i d) := by
    by_cases hi : Pinned v x i
    · obtain ⟨d,hd⟩ := ht i hi
      exact ⟨d,fun _ _ _ hp => hd.axis h hp,fun _ => hd⟩
    rcases hr i with ⟨j,k,hjk,⟨d,e,hp⟩,⟨a,b,hq⟩⟩ | ⟨j,hj,hp⟩
    · refine ⟨d,?_,fun he => (hi he).elim⟩
      intro l u w hw
      by_cases hne : j = l
      · subst l
        exact (h.axis_agreement hjk hw hq).symm.trans (h.axis_agreement hjk hp hq)
      exact h.axis_agreement hne hp hw
    rcases hj with rfl | hj
    · exact (hi hp).elim
    obtain ⟨r,hh⟩ := ht j hp
    obtain ⟨d,hd⟩ := h.axis_from_neighbor hj hh
    exact ⟨d,hd,fun he => (hi he).elim⟩
  choose a hb hc using ha
  exact ⟨a,fun i j d e hp => ⟨hb i _ _ _ hp,hb j _ _ _ hp.swap⟩,hc⟩

#print axioms Frame.mixed_axes

end
end SquareAxes
