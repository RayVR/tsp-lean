import Rungs.Close
import Prescribed.SmallCuts

/-!
# The cut bound follows from the row prices and the degrees
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E H : Type} [Fintype E] [Fintype H]
    {g : E → V × V} {a : H → Pin → V} {n : E → ℕ}

omit [Fintype E] in
theorem two_exits {S : Finset E} (he : EvenState g S) (hc : Connected g S)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    2 ≤ ∑ e ∈ S, jump (f (g e).1) (f (g e).2) := by
  have hz : ((∑ e ∈ S, jump (f (g e).1) (f (g e).2) : ℕ) : 𝔽) = 0 := by
    have ht := Paired.boundary_cast_two (g := g) S f
    rw [← sum_coe_sort S]
    exact ht.trans (he (fun i => (f i).toNat))
  have hn : (∑ e ∈ S, jump (f (g e).1) (f (g e).2)) ≠ 0 := by
    intro h
    obtain ⟨u,v,huv⟩ := hf
    apply huv
    apply hc f _ u v
    intro e he
    simpa [jump] using (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h e he
  have hne : (∑ e ∈ S, jump (f (g e).1) (f (g e).2)) ≠ 1 := by
    intro h
    simp [h] at hz
  omega

omit [Fintype E] [Fintype H] in
theorem counts_le {n : E → ℕ} (hn : ∀ e, n e ≤ 4) (e : E ⊕ H × 𝔽) :
    counts n e ≤ 4 := by
  cases e with
  | inl i => exact hn i
  | inr i => exact le_rfl

theorem Flexible.cut [Fintype V] (h : Flexible g n a) (hn : ∀ e, n e ≤ 4)
    (t : H → 𝔽) (hr : ∀ q : V → ℕ, (∑ e,
      (q (close g a t e).1 + q (close g a t e).2)) = 4 * ∑ v, q v)
    (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 4 ≤ boundary (close g a t) f := by
  let w (e : E ⊕ H × 𝔽) := jump (f (close g a t e).1) (f (close g a t e).2)
  obtain ⟨S,he,hc,hw⟩ := h.cheap t (fun e => w e)
  have hlow : (2:ℝ) ≤ ∑ e ∈ S, (w e : ℝ) := by exact_mod_cast two_exits he hc f hf
  have hu : target (counts n) (fun e => (w e : ℝ)) ≤ 4 * (boundary (close g a t) f : ℝ) := by
    rw [boundary,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast counts_le hn e) (Nat.cast_nonneg _)
  have hb : 3 ≤ boundary (close g a t) f := by
    exact_mod_cast (show (3:ℝ) ≤ boundary (close g a t) f by linarith)
  have hpar := CyclePorts.boundary_add_two_mul_internal _ hr f
  omega

#print axioms Flexible.cut

end
end RailBridge.Rungs
