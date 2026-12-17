import ChainTerminals
import ChainCounts
import ChainMates
import ChainParity
import ChainDefect

/-!
# Lower bounds on one chain side

This file gives lower bounds on the cut sum `Y` for a color `f : V → Bool` with two different values.
The proof uses the mate involution `σ`, the count of free vertices, mismatch parity, and `freeCut_bounds`.
If `f` has one value on all three terminals, the lower bound is `4`.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma respects_of_mismatch_zero
    {τ σ : V → V} {S : Finset (V × V)} {f : V → Bool}
    (hσ : ∀ e ∈ S, σ e.1 = e.2)
    (hzero :
      (univ.filter (fun v => f v ≠ f (τ v))).card +
        (univ.filter (fun v => f v ≠ f (σ v))).card = 0) :
    Respects τ S f := by
  have hτ0 : (univ.filter (fun v => f v ≠ f (τ v))).card = 0 := by omega
  have hσ0 : (univ.filter (fun v => f v ≠ f (σ v))).card = 0 := by omega
  have hτ_empty : univ.filter (fun v => f v ≠ f (τ v)) = ∅ := card_eq_zero.mp hτ0
  have hσ_empty : univ.filter (fun v => f v ≠ f (σ v)) = ∅ := card_eq_zero.mp hσ0
  constructor
  · intro x
    by_contra hne
    have hx : x ∈ univ.filter (fun v => f v ≠ f (τ v)) := mem_filter.mpr ⟨mem_univ x, hne⟩
    rw [hτ_empty] at hx
    exact not_mem_empty x hx
  · intro e he
    by_contra hne
    have hne' : f e.1 ≠ f (σ e.1) := by
      rw [hσ e he]
      exact hne
    have he1 : e.1 ∈ univ.filter (fun v => f v ≠ f (σ v)) := mem_filter.mpr ⟨mem_univ e.1, hne'⟩
    rw [hσ_empty] at he1
    exact not_mem_empty e.1 he1

private lemma exists_majority_free
    {S : Finset (V × V)} {N : ℕ} (f : V → Bool)
    (hU : (free S univ).card = 2 * N + 3) :
    ∃ b : Bool, ((free S univ).filter (fun v => f v ≠ b)).card ≤ N + 1 := by
  set U := free S univ
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := U) (p := fun v => f v = true)
  have hfalse : U.filter (fun v => f v ≠ false) = U.filter (fun v => f v = true) := by
    ext v
    simp
  by_cases hle : (U.filter (fun v => f v ≠ true)).card ≤ N + 1
  · exact ⟨true, hle⟩
  · refine ⟨false, ?_⟩
    rw [hfalse]
    change (U.filter (fun v => f v = true)).card + (U.filter (fun v => f v ≠ true)).card = U.card at hsplit
    omega

/-- For each color `f : V → Bool` with two different values, the cut sum `Y` is more than or equal
to `2`. If `f` has one value on all terminals in `tips τ univ`, then `Y` is more than or equal
to `4`. -/
theorem side_cut_bounds
    {τ : V → V} {S : Finset (V × V)} {X : V → V → ℝ}
    (hτ : Function.Involutive τ)
    (hS : Valid τ S)
    (htips : (tips τ univ).card = 3)
    (hcomp : ∀ B ∈ parts τ S,
      (free S B).Nonempty ∧ (free S B).card + (tips τ B).card = 2 ∧
        B.card = 2 * len B + (free S B).card)
    (hN : 12 ≤ (pairs τ S).card)
    (hnn : ∀ u v, 0 ≤ X u v)
    (hsym : ∀ u v, X u v = X v u)
    (hrow : ∀ u, ∑ v, X u v = 1)
    (hone : ∀ e ∈ S, X e.1 e.2 = 1)
    (hx : ∀ u ∈ free S univ, ∀ v ∈ free S univ,
      4 * ((pairs τ S).card : ℝ) * X u v ≤ 3)
    (hzero : ∀ u ∈ free S univ, ∀ v ∈ free S univ,
      part τ S u = part τ S v ∨ (part τ S u ∉ pairs τ S ∧ part τ S v ∉ pairs τ S) → X u v = 0)
    (f : V → Bool) :
    let Y : ℝ :=
      ((univ.filter (fun v => f v ≠ f (τ v))).card : ℝ) +
        ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v
    (∃ x y, f x ≠ f y) → 2 ≤ Y ∧ ((∃ c, ∀ u ∈ tips τ univ, f u = c) → 4 ≤ Y) := by
  intro Y hnc
  obtain ⟨σ, hσ_inv, hσ_edge, hσ_fix, hσ_cov⟩ := exists_mate_involution hS.1
  set Aτ : ℕ := (univ.filter (fun v => f v ≠ f (τ v))).card
  set Aσ : ℕ := (univ.filter (fun v => f v ≠ f (σ v))).card
  set A : ℕ := Aτ + Aσ
  have hY : Y = freeCut S X f + (A : ℝ) := by
    have hcut := cut_sum_eq_free_add_matched hsym hrow hnn hone f
      (fun u hu => (hσ_fix u).mpr hu) hσ_cov
    change (Aτ : ℝ) + (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) =
      freeCut S X f + ((Aτ + Aσ : ℕ) : ℝ)
    rw [hcut]
    unfold freeCut
    push_cast
    ring
  have hA_even : A % 2 = 0 := by
    have h1 : Aτ % 2 = 0 := card_mismatch_mod_two hτ f
    have h2 : Aσ % 2 = 0 := card_mismatch_mod_two hσ_inv f
    omega
  have hfc_nn : 0 ≤ freeCut S X f :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => hnn u v
  have hU_card : (free S univ).card = 2 * (pairs τ S).card + 3 :=
    card_free_univ htips hcomp
  obtain ⟨b, hD_le⟩ := exists_majority_free f hU_card
  set D := (free S univ).filter (fun v => f v ≠ b)
  have hfr : ∀ u ∈ free S univ, ∑ v ∈ free S univ, X u v = 1 :=
    free_row_sum hsym hrow hnn hone
  have hfree_pairs : ∀ B ∈ pairs τ S, (free S B).card = 2 := by
    intro B hB
    have hBparts : B ∈ parts τ S := (mem_filter.mp hB).1
    have hBtips : tips τ B = ∅ := (mem_filter.mp hB).2
    have hsum := (hcomp B hBparts).2.1
    rw [hBtips, card_empty] at hsum
    omega
  obtain ⟨hfc_ne, hfc_3, hfc_2⟩ :=
    freeCut_bounds hN hD_le hnn hsym hfr hx hzero hfree_pairs
  by_cases hDne : D.Nonempty
  · have hfc2 : 2 ≤ freeCut S X f := hfc_ne hDne
    refine ⟨?_, ?_⟩
    · have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      linarith
    · rintro ⟨c, htips_c⟩
      by_contra hlt
      push_neg at hlt
      have hA0 : A = 0 := by
        by_contra hAne
        have hA2 : 2 ≤ A := by omega
        have hA2R : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      have hresp : Respects τ S f := respects_of_mismatch_zero hσ_edge hA0
      have hfc_lt4 : freeCut S X f < 4 := by
        have hA0R : (A : ℝ) = 0 := by exact_mod_cast hA0
        linarith
      have hD_le1 : D.card ≤ 1 := by
        by_contra hgt1
        by_cases hD2 : D.card = 2
        · exact not_lt_of_ge (hfc_2 hresp hD2) hfc_lt4
        · have hD3 : 3 ≤ D.card := by omega
          exact not_lt_of_ge (hfc_3 hD3) hfc_lt4
      have hconst : ∀ v : V, f v = b :=
        constant_of_respects (fun B hB => (hcomp B hB).1) (fun B hB => (hcomp B hB).2.1)
          htips htips_c hresp hD_le1
      obtain ⟨x, y, hxy⟩ := hnc
      exact hxy ((hconst x).trans (hconst y).symm)
  · have hfree_eq : ∀ u ∈ free S univ, f u = b := by
      intro u hu
      by_contra hne
      exact hDne ⟨u, mem_filter.mpr ⟨hu, hne⟩⟩
    have hAne : A ≠ 0 := by
      intro hA0
      have hresp : Respects τ S f := respects_of_mismatch_zero hσ_edge hA0
      have hconst : ∀ v : V, f v = b := by
        intro v
        obtain ⟨u, hu⟩ := hS.2 v
        have huB : u ∈ part τ S v := (mem_sdiff.mp hu).1
        have huU : u ∈ free S univ := mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩
        exact ((mem_part.mp huB) f hresp).trans (hfree_eq u huU)
      obtain ⟨x, y, hxy⟩ := hnc
      exact hxy ((hconst x).trans (hconst y).symm)
    refine ⟨?_, ?_⟩
    · have hA2 : 2 ≤ A := by omega
      have hA2R : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
      linarith
    · rintro ⟨c, htips_c⟩
      have hA4 : 4 ≤ A := by
        by_cases hbc : b = c
        · have hτ_fix : ∀ v, τ v = v → f v = b := by
            intro v hv
            rw [hbc]
            exact htips_c v (mem_filter.mpr ⟨mem_univ v, hv⟩)
          have hσ_fix_f : ∀ v, σ v = v → f v = b := by
            intro v hv
            exact hfree_eq v ((hσ_fix v).mp hv)
          have hmod4 : A % 4 = 0 := card_mismatch_add_mod_four hτ hσ_inv f b hτ_fix hσ_fix_f
          omega
        · have hA3 : 3 ≤ A := by
            have hle := tips_card_le_mismatch_add hσ_edge
              (fun B hB => (hcomp B hB).1) (fun B hB => (hcomp B hB).2.1)
              hbc htips_c hfree_eq
            rw [htips] at hle
            exact hle
          omega
      have hA4R : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA4
      linarith

#print axioms side_cut_bounds

end TerminalChains
