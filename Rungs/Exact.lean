import Rungs.Close
import SignedLoads

/-!
# Connected even sets with exact frequencies
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E H : Type} [Fintype E] [Fintype H]
    {g : E → V × V} {a : H → Pin → V} {n : E → ℕ}

/-- A common list of edge sets. Each edge occurs at the specified rate.
No row uses a repeated edge. -/
theorem Flexible.sets [DecidableEq E] [DecidableEq H] (h : Flexible g n a) (t : H → 𝔽) :
    ∃ q : ℕ, 0 < q ∧ ∃ S : Fin (6*q) → Finset (E ⊕ H × 𝔽),
      (∀ i, EvenState (close g a t) (S i) ∧ Connected (close g a t) (S i)) ∧
      ∀ e, (∑ i, if e ∈ S i then 1 else 0) = q * counts n e := by
  classical
  let J := {s : Finset (E ⊕ H × 𝔽) // EvenState (close g a t) s ∧ Connected (close g a t) s}
  let L (j : J) (e : E ⊕ H × 𝔽) : ℕ := if e ∈ j.val then 1 else 0
  obtain ⟨q,hq,f,hf⟩ := signed_load 6 (by decide) L (counts n) (by
    intro w
    obtain ⟨s,he,hc,hw⟩ := h.cheap t w
    refine ⟨⟨s,he,hc⟩,?_⟩
    have hi (e : E ⊕ H × 𝔽) :
        (counts n e : ℝ) / (6 : ℕ) * w e = (counts n e : ℝ) * w e / 6 := by
      push_cast
      ring
    simp only [L,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter,hi,← sum_div]
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 6)).mpr hw)
  exact ⟨q,hq,fun i => (f i).val,fun i => (f i).property,hf⟩

#print axioms Flexible.sets

end
end RailBridge.Rungs
