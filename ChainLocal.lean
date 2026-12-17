import ChainMoment

/-!
Each conditioning on a valid set leaves the chosen edges fixed.
The new mass at two free endpoints is small relative to the current mass.
-/

namespace TerminalChains
open Finset OddConditioning ChainMass

variable {V : Type} [Fintype V] [DecidableEq V]
  {τ : V → V} {S : Finset (V × V)} {p : ℕ}

/-- The number of free chains falls by one after a valid extension at two free endpoints. -/
theorem pairs_card_step (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) {u v : V} (hu : u ∉ covered S) (hv : v ∉ covered S)
    (h : Valid τ (insert (u,v) S)) :
    (pairs τ S).card = (pairs τ (insert (u,v) S)).card + 1 := by
  have hs := h.mono (subset_insert (u,v) S)
  have hc := card_pairs_add_half_covered ht hV (hs.counts hτ)
  have ha := card_pairs_add_half_covered ht hV (h.counts hτ)
  have hne : u ≠ v := h.1.1 _ (mem_insert_self _ _)
  rw [covered_insert, card_insert_of_not_mem (by simp [hu,hne]),
    card_insert_of_not_mem hv] at ha
  omega

private theorem coeff_zero_succ (n : ℕ) :
    coeff (n+1) 0 = 2 * ((n+1 : ℕ) : ℝ) * coeff n 0 := by
  simp [coeff,prod_range_succ]
  ring

/-- Each positive extension ratio at free endpoints is at most three quarters divided by the chain count. -/
theorem entry_bound (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hb : 11*(S.card+1) ≤ p) (hs : Valid τ S)
    (u : V) (hu : u ∈ free S univ) (v : V) (hv : v ∈ free S univ) :
    4*((pairs τ S).card : ℝ) *
      (sideMoment τ p (insert (u,v) S) / sideMoment τ p S) ≤ 3 := by
  by_cases h : Valid τ (insert (u,v) S)
  · have hp := sideMoment_pos hτ ht hV (by omega) hs
    rw [← mul_div_assoc,div_le_iff₀ hp,sideMoment_valid _ h,sideMoment_valid _ hs,
      ← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (zero_coeff_pos _).le
    obtain ⟨h₁,h₂⟩ := hs.budget hτ ht hV
    obtain ⟨h₃,h₄⟩ := h.budget hτ ht hV
    have h₅ := card_insert_le (u,v) S
    obtain ⟨hc,hl,_⟩ := bounds (pairs τ S) len (by omega)
    obtain ⟨_,_,hh⟩ := bounds (pairs τ (insert (u,v) S)) len (by omega)
    have he := pairs_card_step hτ ht hV (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2 h
    have h6 := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (pairs τ S).card)
    rw [he,coeff_zero_succ] at hc hl
    rw [he] at h6 ⊢
    linarith
  rw [sideMoment_invalid _ h,zero_div,mul_zero]
  norm_num

/-- Two ends of one chain, or two ends of terminal chains, cannot form an edge. -/
theorem entry_zero (hτ : Function.Involutive τ) (hs : Valid τ S) (p : ℕ)
    (u : V) (hu : u ∈ free S univ) (v : V) (hv : v ∈ free S univ)
    (hh : part τ S u = part τ S v ∨ (part τ S u ∉ pairs τ S ∧ part τ S v ∉ pairs τ S)) :
    sideMoment τ p (insert (u,v) S) = 0 := by
  apply sideMoment_invalid
  rw [valid_insert_iff hτ hs (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2]
  tauto

#print axioms entry_bound
#print axioms entry_zero

end TerminalChains
