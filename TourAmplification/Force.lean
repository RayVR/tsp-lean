import TourAmplification.Visits

/-!
# When prescribed visits force connectivity

A cut in the original graph must contain a cut of the split graph
that requires an odd number of traversals. The converse uses price
one on the original cut and zero elsewhere.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section


namespace Visits
variable {V E I J : Type} [Fintype E] [Fintype J]
    {c : J → V} {g : E → (V ⊕ J) × (V ⊕ J)}
    {t : I → V} {x w : E → ℝ} {p A : I → ℝ}

variable {s u : V}

/-- Each nonconstant cut contains a required odd cut before projection. -/
def Forces (c : J → V) (g : E → (V ⊕ J) × (V ⊕ J)) (s u : V) : Prop :=
  ∀ f, Nonconstant f → ∃ z,
    (crossing (copies c) (fun _ => 1) z % 2 ≠
      (if z (.inl s) = z (.inl u) then 0 else 1)) ∧
    ∀ e, z (g e).1 ≠ z (g e).2 →
      f (project c g e).1 ≠ f (project c g e).2

theorem Forces.spans {m : E → ℕ} (h : Forces c g s u) (hm : Accepts c g m s u) :
    Spans (project c g) m := by
  intro f hf
  obtain ⟨z,hz,he⟩ := h f hf
  have hp : 0 < crossing g m z := Nat.pos_of_ne_zero fun h0 =>
    hz (by simpa only [h0,add_zero] using hm z)
  refine hp.trans_le (sum_le_sum fun e _ => ?_)
  by_cases h : z (g e).1 ≠ z (g e).2
  · rw [if_pos h,if_pos (he e h)]
  rw [if_neg h]
  exact Nat.zero_le _

variable [Fintype V]

/-- The cut condition is necessary even if there is no bound on the cost. -/
theorem forces_iff (hl : ∀ e, (g e).1 ≠ (g e).2) :
    Forces c g s u ↔ ∀ m, Accepts c g m s u → Spans (project c g) m := by
  refine ⟨fun h _ hm => h.spans hm, ?_⟩
  intro h f hf
  by_contra! hn
  let y (e : E) : ℝ := if f (project c g e).1 = f (project c g e).2 then 1 else 0
  let w (e : E) : ℝ := if f (project c g e).1 = f (project c g e).2 then 0 else 1
  let t := fun i : Bool => if i then u else s
  let p := fun i : Bool => if i then (1:ℝ) else 0
  have hy (e) : 0 ≤ y e := by unfold y; split <;> norm_num
  have hw (e) : 0 ≤ w e := by unfold w; split <;> norm_num
  have hc (z) : need c t p false z ≤ mass g y z := by
    simp only [need,Fintype.sum_bool,t,p,ite_true,Bool.false_eq_true,ite_false,ite_self,add_zero]
    by_cases he : crossing (copies c) (fun _ => 1) z % 2 =
        (if z (.inl s) = z (.inl u) then 0 else 1)
    · rw [if_pos he]
      exact sum_nonneg fun e _ => by split <;> [exact hy e;exact le_rfl]
    rw [if_neg he]
    obtain ⟨e,he,hf⟩ := hn z he
    have h1 : y e = 1 := if_pos hf
    rw [mass]
    exact le_trans (le_of_eq (by simp only [if_pos he,h1]))
      (single_le_sum (f := fun k => if z (g k).1 ≠ z (g k).2 then y k else 0)
        (fun k _ => by simp only; split <;> [exact hy k; exact le_rfl]) (mem_univ e))
  have ha (i m) (hm : Accepts c g m (t false) (t i)) : p i ≤ price w m := by
    cases i
    · exact sum_nonneg fun e _ => mul_nonneg (hw e) (Nat.cast_nonneg _)
    have hp : (1 : ℝ) ≤ crossing (project c g) m f := by
      exact_mod_cast (h m hm f hf)
    refine hp.trans_eq ?_
    rw [crossing,price,Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : f (project c g e).1 = f (project c g e).2 <;> simp [w,he]
  have hb := bound false hl hw hy (p := p) (fun i => by cases i <;> simp [p])
    (by norm_num [Fintype.sum_bool,p]) hc ha
  have h0 : ∑ e, y e * w e = 0 := sum_eq_zero fun e _ => by
    unfold w y
    split <;> simp
  norm_num [Fintype.sum_bool,p,h0] at hb

#print axioms forces_iff

end Visits
end
end TourAmplification
