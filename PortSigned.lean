import TwoPort

/-!
# Signed price test for a two-port piece

A real value `u` adds a signed cost to the `true` response.
Select a fee that makes the minimum adjusted costs equal in the two modes.
-/

namespace RailBridge.TwoPort
open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Bool → V} {B : Finset E}

private theorem response_nonempty
    (h : ∀ (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ u : ℝ,
      ∃ t S H, Response g a t S H ∧
        (∑ e ∈ H, w e) + (if t then u else 0) ≤ (∑ e ∈ B, w e) / 6 + u / 3)
    (t : Bool) : ∃ S H, Response g a t S H := by
  obtain ⟨t', S, H, hR, hle⟩ := h (fun _ => 0) (fun _ => le_rfl) (if t then -1 else 1)
  cases t <;> cases t'
  · exact ⟨S, H, hR⟩
  · simp at hle
    linarith
  · simp at hle
    linarith
  · exact ⟨S, H, hR⟩

private theorem exists_min_response
    (hne : ∀ t, ∃ S H, Response g a t S H) (w : E → ℝ) (t : Bool) :
    ∃ S H, Response g a t S H ∧
      ∀ S' H', Response g a t S' H' → ∑ e ∈ H, w e ≤ ∑ e ∈ H', w e := by
  classical
  let A : Finset (Finset E × Finset E) := univ.filter fun p => Response g a t p.1 p.2
  have hA : A.Nonempty := by
    obtain ⟨S, H, hR⟩ := hne t
    exact ⟨(S, H), mem_filter.mpr ⟨mem_univ _, hR⟩⟩
  obtain ⟨⟨S, H⟩, hp, hmin⟩ := A.exists_min_image (fun p => ∑ e ∈ p.2, w e) hA
  refine ⟨S, H, (mem_filter.mp hp).2, fun S' H' hR' => ?_⟩
  exact hmin (S', H') (mem_filter.mpr ⟨mem_univ _, hR'⟩)

/-- The signed price test is equivalent to the two response bounds together. -/
theorem piece_iff_signed (he : EvenState g univ) :
    Piece g a B ↔ ∀ (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ u : ℝ,
      ∃ t S H, Response g a t S H ∧
        (∑ e ∈ H, w e) + (if t then u else 0) ≤ (∑ e ∈ B, w e) / 6 + u / 3 := by
  constructor
  · intro hp w hw u
    obtain ⟨S, H, hR, hle⟩ := hp.price w hw
    by_cases ht : (∑ e ∈ H true, w e) + u ≤ (∑ e ∈ B, w e) / 6 + u / 3
    · exact ⟨true, S true, H true, hR true, by simpa using ht⟩
    · exact ⟨false, S false, H false, hR false, by simp; linarith⟩
  · intro h
    refine ⟨he, fun w hw => ?_⟩
    have hne := response_nonempty h
    obtain ⟨St, Ht, hRt, hmt⟩ := exists_min_response hne w true
    obtain ⟨Sf, Hf, hRf, hmf⟩ := exists_min_response hne w false
    let u : ℝ := (∑ e ∈ Hf, w e) - ∑ e ∈ Ht, w e
    obtain ⟨t, S, H, hR, hle⟩ := h w hw u
    refine ⟨fun b => cond b St Sf, fun b => cond b Ht Hf, ?_, ?_⟩
    · intro b
      cases b
      · exact hRf
      · exact hRt
    · dsimp only [cond]
      cases t
      · have hm := hmf S H hR
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, u] at hle
        linarith
      · have hm := hmt S H hR
        simp only [↓reduceIte, u] at hle
        linarith

#print axioms piece_iff_signed

end RailBridge.TwoPort
