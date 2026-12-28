import TourAmplification.FourCosts

/-!
# Compatibility for both orders of the two links

The difference between the two open costs can pay for a difference
in the closed costs. Only the absolute differences matter when both
orders must work.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

variable {U V E F : Type} [Fintype E] [Fintype F]
    {g : E → U × U} {h : F → V × V} {s : U} {t : V}
    {a : Bool → U} {b : Bool → V}
    {x w : E → ℝ} {y z : F → ℝ} {d : ℕ} {L R : ℝ}
variable {D P K Q : Bool → ℝ} {T : ℝ}

theorem FourCosts.reverse (hh : FourCosts g w s a T D P) :
    FourCosts g w s (fun i => a (!i)) T D (fun i => P (!i)) := by
  refine ⟨fun i => ?_,fun _ => hh.2 _⟩
  have q (m : E → ℕ) :
      Ends g m (a false) (a true) i.toNat ↔ Ends g m (a true) (a false) i.toNat := by
    unfold Ends
    apply forall_congr'
    intro f
    simp only [eq_comm (a := f (a true)) (b := f (a false))]
  refine ⟨(hh.1 i).1,fun m h e => (hh.1 i).2.1 _ h ((q m).mpr e),fun h => ?_⟩
  obtain ⟨m,hc,he,hp⟩ := (hh.1 i).2.2 h
  exact ⟨m,hc,(q m).mp he,hp⟩

private theorem equal_gap (u v : ℝ) :
    min |u + v| |u - v| = |(|u| - |v|)| := by
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonneg (add_nonneg hu hv)]
    exact min_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [abs_of_nonneg hu,abs_of_nonpos hv,abs_of_nonneg (sub_nonneg.mpr (hv.trans hu)),sub_neg_eq_add]
    exact min_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [abs_of_nonpos hu,abs_of_nonneg hv,abs_of_nonpos (sub_nonpos.mpr (hu.trans hv)),
      show -u - v = -(u + v) by ring,abs_neg]
    exact min_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [abs_of_nonpos hu,abs_of_nonpos hv,abs_of_nonpos (add_nonpos hu hv),
    neg_sub_neg,abs_sub_comm v u]
  exact min_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- The excess over a side allowance for a prescribed parity. -/
def excess (D P : Bool → ℝ) (L : ℝ) (j : Bool) : ℝ :=
  D j + P false + P true - L

private theorem fits_gap :
    Fits D P K Q (L + R) ↔
    excess D P L true + excess K Q R true ≤ 0 ∨
    excess D P L false + excess K Q R false ≤ |P false - P true + (Q false - Q true)| := by
  rw [Fits,or_comm,le_abs]
  unfold excess
  constructor
  · rintro (h | ⟨i,h⟩)
    · exact Or.inl (by linarith)
    cases i
    · exact Or.inr (Or.inr (by linarith))
    exact Or.inr (Or.inl (by linarith))
  rintro (h | h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨true,by linarith⟩
  exact Or.inr ⟨false,by linarith⟩

/-- This criterion permits either order and all nonnegative tolls. -/
theorem both_orders (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 ≤ z e) (ht : 0 ≤ L + R)
    (hl : FourCosts g w s a (L + R) D P) (hr : FourCosts h z t b (L + R) K Q) :
    LinkBound g h w z s t a b (L + R) ∧
      LinkBound g h w z s t a (fun i => b (!i)) (L + R) ↔
    excess D P L true + excess K Q R true ≤ 0 ∨
    excess D P L false + excess K Q R false ≤ |(|P false - P true| - |Q false - Q true|)| := by
  rw [link_bound_iff hw hz ht hl hr,link_bound_iff hw hz ht hl hr.reverse,
    fits_gap,fits_gap,← equal_gap,le_min_iff]
  simp only [Bool.not_false,Bool.not_true,excess]
  rw [show Q true - Q false = -(Q false - Q true) by ring,← sub_eq_add_neg,
    show K true + Q true + Q false = K true + Q false + Q true by ring,
    show K false + Q true + Q false = K false + Q false + Q true by ring]
  tauto

/-- One common convex combination suffices on the two sides.
Each side can choose its walks independently. -/
theorem common_mix (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 ≤ z e) (ht : 0 ≤ L + R)
    (hl : FourCosts g w s a (L + R) D P) (hr : FourCosts h z t b (L + R) K Q)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hP : p * D false + (1 - p) * D true + P false + P true ≤ L)
    (hQ : p * K false + (1 - p) * K true + Q false + Q true ≤ R) :
    LinkBound g h w z s t a b (L + R) ∧
      LinkBound g h w z s t a (fun i => b (!i)) (L + R) := by
  apply (both_orders hw hz ht hl hr).mpr
  by_cases h : excess D P L true + excess K Q R true ≤ 0
  · exact Or.inl h
  right
  apply le_trans _ (abs_nonneg _)
  by_contra! hh
  have hh' := lt_of_not_ge h
  have h1 := mul_nonneg (sub_nonneg.mpr hp') (le_of_lt hh')
  have h2 := mul_pos (lt_of_le_of_ne hp (by
    intro e
    rw [← e] at hP hQ
    unfold excess at hh'
    linarith)) hh
  unfold excess at h1 h2
  linarith only [h1,h2,hP,hQ]

/-- A single new terminal can use either port.
All three options refer only to the old graph. -/
theorem endpoint (hw : ∀ e, 0 ≤ w e) (ht : 0 ≤ T) (hl : FourCosts g w s a T D P) :
    LinkBound g (fun e : Empty => Empty.elim e) w (fun _ => 0) s () a (fun _ => ()) T ↔
    (∃ i, D false + 2 * P i ≤ T) ∨ D true + P false + P true ≤ T := by
  have hc (p : ℕ) : WalkCost (fun e : Empty => Empty.elim e) (fun _ => 0) () () p T 0 := by
    refine ⟨le_rfl,fun m _ _ => price_nonneg (fun _ => le_rfl) m,
      fun _ => ⟨fun _ => 0,?_,?_,?_⟩⟩
    · rintro f ⟨u,v,h⟩
      exact False.elim (h (congrArg f (Subsingleton.elim u v)))
    · intro f
      simp [crossing]
    simp [price]
  have hr : FourCosts (fun e : Empty => Empty.elim e) (fun _ => 0) () (fun _ => ())
      T (fun _ => 0) (fun _ => 0) := ⟨fun _ => hc _,fun _ => hc _⟩
  rw [link_bound_iff hw (fun _ => le_rfl) ht hl hr]
  simp only [Fits,add_zero]

#print axioms both_orders
#print axioms common_mix
#print axioms endpoint
end
end TourAmplification
