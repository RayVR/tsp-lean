import Rungs.Compose

/-!
# Close the remaining rail pairs
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E H : Type} [Fintype E] [Fintype H]
    {g : E → V × V} {a : H → Pin → V} {n : E → ℕ}

def close (g : E → V × V) (a : H → Pin → V) (t : H → 𝔽) : E ⊕ H × 𝔽 → V × V
  | .inl e => g e
  | .inr (h,i) => track (a h) (t h) i

def counts (n : E → ℕ) : E ⊕ H × 𝔽 → ℕ := Sum.elim n (fun _ => 4)

def select (x : E → Bool) (s : H → Use) : Finset (E ⊕ H × 𝔽) :=
  univ.filter fun e => Sum.elim x (fun p => active (s p.1) p.2) e = true

theorem Realizes.close {t : H → 𝔽} {x : E → Bool} {s : H → Use}
    (h : Realizes g a t none x s) :
    EvenState (Rungs.close g a t) (select x s) ∧ Connected (Rungs.close g a t) (select x s) := by
  constructor
  · intro f
    have hf := h.even f
    simp only [edgeSum,boundary_tracks] at hf
    simpa only [select,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Sum.elim_inl,Sum.elim_inr,Rungs.close] using hf
  intro f hf
  exact h.connected f (fun i hi => hf (.inl i) (by simp [select,hi]))
    (fun k _ j hj => hf (.inr (k,j)) (by simp [select,hj]))

def railFee (w : E ⊕ H × 𝔽 → ℝ) (h : H) (s : Use) :=
  ∑ i, if active s i then w (.inr (h,i)) else 0

theorem Flexible.cheap (h : Flexible g n a) (t : H → 𝔽) (w : E ⊕ H × 𝔽 → ℝ) :
    ∃ S, EvenState (close g a t) S ∧ Connected (close g a t) S ∧
      6 * (∑ e ∈ S, w e) ≤ target (counts n) w := by
  obtain ⟨x,s,hx,hc⟩ := h t none (w ∘ Sum.inl) (railFee w)
  refine ⟨_,hx.close.1,hx.close.2,?_⟩
  have hr (i : H) : ∑ u, railFee w i u = 2 * ∑ j, w (.inr (i,j)) := by
    unfold railFee
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun p _ => fee_twice _ _
  simp only [select,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Sum.elim_inl,Sum.elim_inr,counts,target,Nat.cast_ofNat,← mul_sum]
  simp only [allowanceSum,hr,← mul_sum,target,bill,fee,Function.comp_apply] at hc
  unfold railFee at hc
  linarith

#print axioms Flexible.cheap

end
end RailBridge.Rungs
