import PairAnchors

/-!
# Three samples from two even edge sets

Use the two sets and their symmetric difference.
Each pair of edges has different colors in zero or two samples.
For each mark, one difference in the first two samples is sufficient.
-/

namespace RailBridge.Paired

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : Fin 3 → E → Bool}

omit [Fintype V] [DecidableEq E] in
theorem Parity.xor {a b : E → Bool} (ha : Parity g a) (hb : Parity g b) :
    Parity g (fun d => a d ^^ b d) := by
  intro v
  have h : (∑ d ∈ star g v, (a d ^^ b d).toNat) +
      2 * (∑ d ∈ star g v, (a d && b d).toNat) =
      (∑ d ∈ star g v, (a d).toNat) + ∑ d ∈ star g v, (b d).toNat := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun d _ => (show ∀ a b : Bool,
      (a ^^ b).toNat + 2 * (a && b).toNat = a.toNat + b.toNat by decide) _ _
  obtain ⟨i,hi⟩ := ha v
  obtain ⟨j,hj⟩ := hb v
  change Even (∑ d ∈ star g v, (a d ^^ b d).toNat)
  rw [Nat.even_iff]
  omega

omit [Fintype V] [DecidableEq E] in
theorem parity_three (h₀ : Parity g (x 0)) (h₁ : Parity g (x 1))
    (hx : ∀ d, x 2 d = (x 0 d ^^ x 1 d)) : ∀ i, Parity g (x i) := by
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · change Parity g (x 2)
    rw [funext hx]
    exact h₀.xor h₁

omit [Fintype E] [DecidableEq E] in
theorem three_sep (hx : ∀ e, x 2 e = (x 0 e ^^ x 1 e)) (a b : E) :
    sep (fun _ => 1/3) x a b =
      if x 0 a = x 0 b ∧ x 1 a = x 1 b then 0 else 2/3 := by
  unfold sep rate
  simp only [Fin.sum_univ_three,hx]
  cases x 0 a <;> cases x 0 b <;> cases x 1 a <;> cases x 1 b <;> norm_num [diff]

omit [Fintype E] [DecidableEq E] in
theorem three_states (hx : ∀ d, x 2 d = (x 0 d ^^ x 1 d)) (e : Fin 4 → E) :
    (cutState (x 0 ∘ e) = 1 → cutState (x 1 ∘ e) = 2 → cutState (x 2 ∘ e) = 3) ∧
    (cutState (x 0 ∘ e) = 0 → cutState (x 2 ∘ e) = cutState (x 1 ∘ e)) := by
  let s : Bool → Bool → Bool → Fin 4 := fun a b c =>
    if a = b then if a = c then 0 else 1 else if a = c then 2 else 3
  have h : ∀ a b c d f k : Bool,
      (s a b c = 1 → s d f k = 2 → s (a ^^ d) (b ^^ f) (c ^^ k) = 3) ∧
      (s a b c = 0 → s (a ^^ d) (b ^^ f) (c ^^ k) = s d f k) := by
    unfold s
    decide
  simp only [cutState,Function.comp_apply,hx]
  exact h (x 0 (e 0)) (x 0 (e 1)) (x 0 (e 2)) (x 1 (e 0)) (x 1 (e 1)) (x 1 (e 2))

/-- The two selected vertices can have one missing connection in the first sample. -/
theorem three_rank (a b : V) (A B : V → E)
    (hx : ∀ d, x 2 d = (x 0 d ^^ x 1 d))
    (hm : ∀ v, x 0 (A v) ≠ x 0 (B v) ∨ x 1 (A v) ≠ x 1 (B v))
    (hc : ∀ i v c, (c = x i (A v) ∨ c = x i (B v)) →
      ∀ f : V → Bool, (∀ d ∈ color (x i) c, f (g d).1 = f (g d).2) →
        f v = f a ∨ f v = f b)
    (k : Bool) (hab : ∀ i c, (i,c) ≠ ((0 : Fin 3),k) → ∀ f : V → Bool,
      (∀ d ∈ color (x i) c, f (g d).1 = f (g d).2) → f a = f b) :
    ColorRank g (fun _ => 1/3) x := by
  apply rank_of_two_vertices a b A B (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_three]) _ hc
  · refine le_trans (b := ∑ j : Fin 3 × Bool,
      if j = (0,k) then (1/3:ℝ) else 0) ?_ (by simp)
    refine sum_le_sum fun j _ => ?_
    by_cases h : j = (0,k)
    · simp only [h,↓reduceIte]
      split <;> norm_num
    · have hn : ¬ ∃ f : V → Bool,
          (∀ e ∈ color (x j.1) j.2, f (g e).1 = f (g e).2) ∧ f a ≠ f b :=
        fun ⟨f,he,hne⟩ => hne (hab j.1 j.2 h f he)
      simp [h,hn]
  · intro v
    have hne : ¬ (x 0 (A v) = x 0 (B v) ∧ x 1 (A v) = x 1 (B v)) :=
      fun h => (hm v).elim (fun hn => hn h.1) (fun hn => hn h.2)
    rw [three_sep hx,if_neg hne]

#print axioms Parity.xor
#print axioms parity_three
#print axioms three_sep
#print axioms three_states
#print axioms three_rank
end
end RailBridge.Paired
