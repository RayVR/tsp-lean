import SquareSeparation

/-!
# Two cuts on the same pair of squares

Let the first cut be tight. If a second cut changes axis on only one square,
the second cut has weight four or more. Two of the four intersections
contain a corner of the first square and no corner of the second.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}

private def slice (f g : V → Bool) (u : Bool → Bool) (b : Bool) (a : V) : Bool :=
  decide (f a = b ∧ g a ≠ u b)

private def residual (f g : V → Bool) (u : Bool → Bool) (a b : V) : ℝ :=
  2 * fee f a b + fee g a b - fee (slice f g u false) a b - fee (slice f g u true) a b

private theorem residual_nonneg (f g : V → Bool) (u : Bool → Bool) (a b : V) :
    0 ≤ residual f g u a b := by
  cases hf : f a <;> cases hf' : f b <;> cases hg : g a <;> cases hg' : g b <;>
    simp only [residual, fee, slice, hf, hf', hg, hg'] <;>
    cases u false <;> cases u true <;> norm_num

private theorem residual_symm (f g : V → Bool) (u : Bool → Bool) (a b : V) :
    residual f g u a b = residual f g u b a := by
  simp only [residual,fee_symm _ a b]

private theorem part_residual (f g : V → Bool) (u : Bool → Bool) (i : I) :
    part v (residual f g u) i =
      2 * share (view v f i) + share (view v g i) -
        share (view v (slice f g u false) i) - share (view v (slice f g u true) i) := by
  simp only [← part_fee,part,residual,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

private theorem objective_residual [Fintype V] (f g : V → Bool) (u : Bool → Bool) :
    objective (residual f g u) x =
      2 * price x f + price x g - price x (slice f g u false) - price x (slice f g u true) := by
  simp only [price,objective,residual,fee,sub_mul,add_mul,mul_assoc,
    sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

private theorem single_corner (d r s b t : Bool) :
    ∃ q : Bool × Bool, ∀ p : Bool × Bool,
      decide ((axis d p ^^ r) = b ∧ (axis (!d) p ^^ s) ≠ t) = decide (p = q) := by
  revert d r s b t
  decide

private theorem opposite {f g : V → Bool} {i : I} {d : Bool}
    (hf : Along (view v f i) d) (hg : Along (view v g i) (!d)) (u : Bool → Bool) (b : Bool) :
    share (view v (slice f g u b) i) = 1 ∧ PathSubtour.Nonconstant (slice f g u b) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  obtain ⟨q,hq⟩ := single_corner d r s b (u b)
  have he (p : Bool × Bool) : view v (slice f g u b) i p = decide (p = q) := by
    change decide (view v f i p = b ∧ view v g i p ≠ u b) = _
    rw [hr, hs, hq]
  constructor
  · rcases q with ⟨_ | _, _ | _⟩ <;>
      simp only [share,Fintype.sum_prod_type,Fintype.sum_bool] <;> norm_num [fee,he,next]
  · refine ⟨v (i,q), v (i,next q), ?_⟩
    change view v (slice f g u b) i q ≠ view v (slice f g u b) i (next q)
    rw [he, he]
    rcases q with ⟨_ | _, _ | _⟩ <;> decide

private theorem absent {f g : V → Bool} {j : I} {u : Bool → Bool}
    (h : ∀ p, view v g j p = u (view v f j p)) (b : Bool) :
    share (view v (slice f g u b) j) = 0 := by
  have hz (p : Bool × Bool) : view v (slice f g u b) j p = false := by
    change decide (view v f j p = b ∧ view v g j p ≠ u b) = _
    by_cases hb : view v f j p = b <;> simp [h,hb]
  simp [share,fee,hz]

variable [Fintype V] [DecidableEq V] [DecidableEq I]

/-- The price includes one more unit if the second square also splits. -/
theorem Frame.opposite_bound (h : Frame v x) {i j : I} {d e : Bool} {f g : V → Bool}
    (hij : i ≠ j) (hf : price x f = 2)
    (hi : Along (view v f i) d) (hj : Along (view v f j) e)
    (hgi : Along (view v g i) (!d)) (u : Bool → Bool)
    (hu : ∀ p, view v g j p = u (view v f j p)) :
    3 + share (view v g j) ≤ price x g := by
  obtain ⟨h0,h0'⟩ := opposite hi hgi u false
  obtain ⟨h1,h1'⟩ := opposite hi hgi u true
  have hl := h.squares_le {i,j} (residual f g u) (residual_symm f g u) (residual_nonneg f g u)
  simp only [sum_pair hij,part_residual,objective_residual,hi.share_eq,hj.share_eq,hgi.share_eq,
    h0,h1,absent hu,hf] at hl
  linarith [h.price_ge h0', h.price_ge h1']

theorem Frame.axis_agreement (h : Frame v x) {i j k : I} {d e a b : Bool}
    (hjk : j ≠ k) (hp : Pair v x i j d e) (hq : Pair v x i k a b) : a = d := by
  obtain ⟨hij,f,hf,hi,hj⟩ := hp
  obtain ⟨hik,g,hg,hgi,hgk⟩ := hq
  by_contra hn
  have he : a = !d := by cases a <;> cases d <;> simp_all
  subst a
  have hl := h.opposite_bound hij hf hi hj hgi (fun _ => view v g j (false,false))
    (fun p => h.constant_of_pair hik hg hgi hgk hij.symm hjk p _)
  have hn : 0 ≤ share (view v g j) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => fee_nonneg _ _ _)
  linarith

theorem Frame.change_one_axis (h : Frame v x) {i j : I} {d e : Bool} {g : V → Bool}
    (hp : Pair v x i j d e) (hi : Along (view v g i) (!d))
    (hj : Along (view v g j) e) : 4 ≤ price x g := by
  obtain ⟨hij,f,hf,hfi,hfj⟩ := hp
  obtain ⟨s,hs⟩ := hfj
  have he := hj.share_eq
  obtain ⟨t,ht⟩ := hj
  have hl := h.opposite_bound hij hf hfi ⟨s,hs⟩ hi (fun b => b ^^ s ^^ t)
    (by intro p; rw [ht,hs]; simp)
  linarith

#print axioms Frame.axis_agreement
#print axioms Frame.change_one_axis

end
end SquareAxes
