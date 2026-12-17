import ChainPositive
import ChainLarge
import ChainSmall

/-!
A square changes the local cut weights.
Small color classes use conditional row sums.
Large color classes use the variance bound for swaps.
-/

namespace TerminalChains
open Finset
open scoped Classical

variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
  {τ : V → V} {p d : ℕ}

/-- Each nonconstant color needs two crossings, or four if all terminals have one color. -/
noncomputable def sideTarget (τ : V → V) (f : V → Bool) : ℝ :=
  if ∃ u v, f u ≠ f v then (if ∃ c, ∀ u ∈ tips τ univ, f u = c then 4 else 2) else 0

/-- The sum of the two targets and the terminal count gives four directed crossings or more. -/
theorem target_sum (ht : (tips τ univ).card = 3)
    (f : Bool × V → Bool) (hf : ∃ a b, f a ≠ f b) :
    4 ≤ sideTarget τ (fun u => f (false,u)) + sideTarget τ (fun u => f (true,u)) +
      2 * (((tips τ univ).filter (fun v => f (false,v) ≠ f (true,v))).card : ℝ) := by
  refine four_of_side_bounds ht (fun _ => sideTarget τ) ?_ ?_ f hf
  · intro z g
    dsimp only
    unfold sideTarget
    split_ifs <;> norm_num
  · intro z g hg
    dsimp only
    rw [sideTarget, if_pos hg]
    constructor
    · split <;> norm_num
    intro h
    rw [if_pos h]

/-- Positivity at order `97*d+22` suffices for all local cut tests of degree `d`. -/
theorem weighted_side_bound (hτ : Function.Involutive τ) (ht : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2*p+3) (hp : 11*(96*d+21)+12 ≤ p)
    (hpsd : Localizing.PSD (97*d+22) (sideMoment τ p))
    (R : T → Finset (V × V)) (y : T → ℝ) (hR : ∀ i, (R i).card ≤ d)
    (f : V → Bool) :
    let H := weighted R y (sideMoment τ p)
    sideTarget τ f * H ∅ ≤ ((univ.filter (fun v => f v ≠ f (τ v))).card : ℝ) * H ∅ +
      ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), H {(u,v)} := by
  intro H
  have hn : ∀ S : Finset (V × V), S.card ≤ 96*d+22 → 0 ≤ H S :=
    fun S hS => weighted_nonneg hR hpsd S (by omega)
  have h₀ := hn ∅ (by simp)
  have h₁ : ∀ u v : V, 0 ≤ H {(u,v)} := fun _ _ => hn _ (by simp)
  have hs : ∀ S : Finset (V × V), ∀ u v, H (insert (u,v) S) = H (insert (v,u) S) :=
    tilt_swap (tilt_swap (sideMoment_swap τ p))
  have hsym : ∀ u v, H {(u,v)} = H {(v,u)} := hs ∅
  have hmrow : ∀ S : Finset (V × V), S.card < 98*d+22 → ∀ u,
      ∑ v, sideMoment τ p (insert (u,v) S) = sideMoment τ p S :=
    fun _ hS => sideMoment_degree hτ ht hV (by omega)
  have hr : ∀ S : Finset (V × V), S.card ≤ 96*d+21 → ∀ u,
      ∑ v, H (insert (u,v) S) = H S :=
    fun S hS => weighted_row hR hmrow S (by omega)
  have hcut : 0 ≤ ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), H {(u,v)} :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => h₁ _ _
  have hw : 0 ≤ ((univ.filter (fun v => f v ≠ f (τ v))).card : ℝ) * H ∅ :=
    mul_nonneg (Nat.cast_nonneg _) h₀
  by_cases hf : ∃ u v, f u ≠ f v
  case neg =>
    rw [sideTarget, if_neg hf,zero_mul]
    exact add_nonneg hw hcut
  have h4 : sideTarget τ f ≤ 4 := by
    unfold sideTarget
    split_ifs <;> norm_num
  obtain ⟨b,hb⟩ := exists_color_card_le_compl f
  by_cases hA : (univ.filter (fun v => f v = b)).card ≤ 96*d+21
  · refine small_side_bound hτ ht hV hp H f b hf hA
      (fun S hS => hr S (hS.trans hA)) (fun S _ => hs S)
      (fun S hS => hn S (by omega)) ?_ _ ?_
    · intro S hS hz
      apply weighted_invalid
      exact fun hv => (sideMoment_pos hτ ht hV (by omega) hv).ne' hz
    · by_cases hc : ∃ c, ∀ u ∈ tips τ univ, f u = c
      · exact Or.inr ⟨h4,hc⟩
      exact Or.inl (by rw [sideTarget,if_pos hf,if_neg hc])
  apply (mul_le_mul_of_nonneg_right h4 h₀).trans
  by_cases hmis : (univ.filter (fun v => f v ≠ f (τ v))).card ≤ 3
  · have hbnd := large_side_cut hτ ht p d hV (by omega) R y hR
      (Localizing.psd_mono (by omega) hpsd) h₁ hsym (hr ∅ (by simp)) h₀ f b hmis hb (by omega)
    rw [directed_cut_eq_two_mul (X := fun u v => H {(u,v)}) hsym f b]
    apply le_add_of_nonneg_of_le hw
    exact (show (4 : ℝ) * H ∅ = 2 * (2 * H ∅) by ring).le.trans
      (mul_le_mul_of_nonneg_left hbnd (by norm_num))
  apply le_add_of_le_of_nonneg _ hcut
  apply mul_le_mul_of_nonneg_right _ h₀
  exact_mod_cast (show 4 ≤ (univ.filter (fun v => f v ≠ f (τ v))).card by omega)

#print axioms target_sum
#print axioms weighted_side_bound

end TerminalChains
