import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Integral of a drop in a bounded height

A decrease over a price interval of width w charges at most w times
the height bound. Each initial value contributes its full area.
-/

namespace RailBridge.Height
open Finset intervalIntegral
open MeasureTheory (volume)
noncomputable section

private theorem step_area {a p M : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hm : a ≤ M) :
    p * a ≤ ∫ t in (0:ℝ)..M, if t < a then p else 0 := by
  let f (t : ℝ) := if t < a then p else 0
  have hf : Antitone f := by
    intro t u h
    unfold f
    split_ifs <;> linarith
  have he : (∫ _ in (0:ℝ)..a, p) ≤ ∫ t in (0:ℝ)..a, f t :=
    integral_mono_on_of_le_Ioo ha intervalIntegrable_const hf.intervalIntegrable
      (fun t ht => le_of_eq (if_pos ht.2).symm)
  have hz : 0 ≤ ∫ t in a..M, f t := integral_nonneg hm fun t _ => ite_nonneg hp le_rfl
  have hs := integral_add_adjacent_intervals (a := 0) (b := a) (c := M) (μ := volume)
    hf.intervalIntegrable hf.intervalIntegrable
  rw [integral_const,sub_zero,smul_eq_mul,mul_comm] at he
  exact he.trans ((le_add_of_nonneg_right hz).trans hs.le)

private theorem drop_area {f : ℝ → ℝ} {b w : ℝ} (M : ℝ) (hf : Antitone f)
    (hb : ∀ t, 0 ≤ f t ∧ f t ≤ b) (hw : 0 ≤ w) :
    (∫ t in (0:ℝ)..M, f t - f (t + w)) ≤ b * w := by
  have hg : Antitone (fun t => f (t + w)) := fun _ _ h => hf (add_le_add_right h w)
  have hh : (∫ t in (0:ℝ)..w, f t) ≤ ∫ _ in (0:ℝ)..w, b :=
    integral_mono_on hw hf.intervalIntegrable intervalIntegrable_const fun t _ => (hb t).2
  rw [integral_const,sub_zero,smul_eq_mul,mul_comm] at hh
  have hpos : 0 ≤ ∫ t in M..M+w, f t :=
    integral_nonneg (le_add_of_nonneg_right hw) fun t _ => (hb t).1
  have hs (x : ℝ) := integral_add_adjacent_intervals (a := 0) (b := x) (c := M+w) (μ := volume)
    hf.intervalIntegrable hf.intervalIntegrable
  rw [integral_sub hf.intervalIntegrable hg.intervalIntegrable,integral_comp_add_right,zero_add]
  linarith only [hs w,hs M,hh,hpos]

/-- A cut inequality at each positive level gives one bound on the full price. -/
theorem price {I E : Type} [Fintype I] [Fintype E]
    {b w : E → ℝ} {p a : I → ℝ} {f : E → ℝ → ℝ} {M : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hM : 0 ≤ M) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ M)
    (hf : ∀ e, Antitone (f e)) (hb : ∀ e t, 0 ≤ f e t ∧ f e t ≤ b e) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ t : ℝ, 0 < t → (∑ i, if t < a i then p i else 0) ≤
      ∑ e, (f e t - f e (t + w e))) :
    ∑ i, p i * a i ≤ ∑ e, b e * w e := by
  let F (i : I) (t : ℝ) := if t < a i then p i else 0
  let G (e : E) (t : ℝ) := f e t - f e (t + w e)
  have hF (i) (_ : i ∈ univ) : IntervalIntegrable (F i) volume 0 M := by
    apply Antitone.intervalIntegrable
    intro t u h
    unfold F
    split_ifs <;> linarith [hp i]
  have hG (e) (_ : e ∈ univ) : IntervalIntegrable (G e) volume 0 M := by
    have hg : Antitone (fun t => f e (t + w e)) :=
      fun _ _ h => hf e (add_le_add_right h (w e))
    exact (hf e).intervalIntegrable.sub hg.intervalIntegrable
  have hsum : (∫ t in (0:ℝ)..M, ∑ i, F i t) ≤ ∫ t in (0:ℝ)..M, ∑ e, G e t := by
    apply integral_mono_on_of_le_Ioo hM
    · simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ hF
    · simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ hG
    exact fun t ht => h t ht.1
  rw [integral_finset_sum hF,integral_finset_sum hG] at hsum
  exact (sum_le_sum fun i _ => step_area (ha i).1 (hp i) (ha i).2).trans
    (hsum.trans (sum_le_sum fun e _ => drop_area M (hf e) (hb e) (hw e)))

#print axioms price

end
end RailBridge.Height
