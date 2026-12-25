import SpanningPairs
import RepairTriangle

/-!
# Use the repair triangle on the three sets of changes

For one even coloring, pay its two connection costs and the cost
of one spanning tree. This pays for the two other connections in
the test with the alternate colors and the complementary changes.
-/

namespace RailBridge.Chords

open Finset Paired Pairs
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {U : I → I × Bool → 𝔽} {w : I × Bool → ℝ}

omit [Nonempty I] in
theorem flow_balanced {x : I × Bool → 𝔽} (hx : Binary.Flow (edge R) x) : balanced R x := by
  rw [balanced_iff]
  funext i
  have h := boundary_eval R x (Pi.single i 1)
  have hz := hx (Pi.single i 1)
  simp only [Binary.diff,CharTwo.sub_eq_add,edge] at hz
  rw [hz] at h
  simpa [Pi.single_apply,mul_ite] using h

/-- Use the mean over the two possible choices of color. -/
theorem cheaper_mean (hr : Single R) (hU : Columns R U) {x : I × Bool → 𝔽}
    (hx : balanced R x) (w : I × Bool → ℝ) :
    cheaper R U w (changes R x) ≤ (∑ p, w p) / 2 +
      ∑ b, fee (edge R) w (color (fun p => decide (x p = 1)) b) := by
  let D := changes R x
  let c p := code U D (R p)
  let P (b) := part R (code U D) b
  let Q (b) := color (fun p => decide (x p = 1)) b
  have hs : (∑ p ∈ P 0, w p) + (∑ p ∈ P 1, w p) = ∑ p, w p := by
    simp only [P,part,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) (code U D (R p)) with e|e <;> simp [e]
  let a : I × Bool := (Classical.arbitrary I,false)
  have he (p) : x p + c p = x a + c a := fixed_sign hr hU hx p a
  have hf : (∑ b, fee (edge R) w (Q b)) = fee (edge R) w (P 0) + fee (edge R) w (P 1) := by
    have hp (b t) (hh : ∀ r s : 𝔽, r + s = x a + c a → ((decide (r = 1) = b) ↔ s = t)) :
        Q b = P t := by
      ext p
      simpa only [Q,P,part,color,mem_filter,mem_univ,true_and] using
        hh (x p) (c p) (he p)
    rw [Fintype.sum_bool]
    rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) (x a + c a) with h|h
    · rw [hp true 1 (by rw [h]; decide),hp false 0 (by rw [h]; decide),add_comm]
    rw [hp true 0 (by rw [h]; decide),hp false 1 (by rw [h]; decide)]
  change min (switchCost R U w D 0) (switchCost R U w D 1) ≤
    (∑ p, w p) / 2 + ∑ b, fee (edge R) w (Q b)
  rw [hf]
  have h₀ := min_le_left (switchCost R U w D 0) (switchCost R U w D 1)
  have h₁ := min_le_right (switchCost R U w D 0) (switchCost R U w D 1)
  unfold P at hs ⊢
  dsimp only [switchCost] at h₀ h₁ ⊢
  linarith only [h₀,h₁,hs]

/-- A single coloring controls the sum of the two other costs.
The controlling coloring need not split a specified pair of edges. -/
theorem change_triangle (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    {x : I × Bool → 𝔽} (hx : balanced R x) :
    cheaper R U w univ + cheaper R U w (changes R x)ᶜ ≤
      (∑ p, w p) + fee (edge R) w ∅ +
        ∑ b, fee (edge R) w (color (fun p => decide (x p = 1)) b) := by
  let y (p) := code U univ (R p)
  have hy (p) : change R y p = 1 := alternate_change hU p
  have hy' : balanced R y := fun i => (hy _).trans (hy _).symm
  have hz : balanced R (x+y) := by
    rw [balanced_iff,map_add,balanced_iff.mp hx,balanced_iff.mp hy',add_zero]
  have ht : changes R y = univ := by ext; simp [changes,hy]
  have hs : changes R (x+y) = (changes R x)ᶜ := by
    ext i
    simp only [changes,mem_compl,mem_filter,mem_univ,true_and,change_add,hy]
    exact (show ∀ a : 𝔽, a + 1 = 1 ↔ ¬ a = 1 by decide) _
  let c (z : I × Bool → 𝔽) (p) := decide (z p = 1)
  have he : (fun p => c y p ^^ c (x+y) p) = c x := by
    funext p
    exact (show ∀ a b : 𝔽, (decide (b = 1) ^^ decide (a+b = 1)) = decide (a = 1) by decide) _ _
  have h := repair_triangle hr.connected hw ∅ (c y) (c (x+y))
  rw [he] at h
  simp only [union_empty,c] at h
  rw [← ht,← hs]
  linarith only [cheaper_mean hr hU hy' w,cheaper_mean hr hU hz w,h]

#print axioms flow_balanced
#print axioms cheaper_mean
#print axioms change_triangle

end
end RailBridge.Chords
