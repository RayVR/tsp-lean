import JoinLift
import ParityCharacter

/-!
# A metric bound after substitution

A cost on the larger graph gives arbitrary nonnegative prices to the
external edges. The base graph only needs a tour bound for metrics.
-/

namespace RailBridge.Join

open Finset TSPRealTours

noncomputable section

variable {k : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {W : V → Type} [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)]
    {g : E → V × V}

/-- A metric tour bound survives independent substitutions at all vertices.
The external edges can meet the same port more than one time. -/
theorem substitution [NeZero k] [Nontrivial (Σ v, W v)]
    (g : E → V × V) (t : E → Fin k × Fin k) (a : ∀ v, Fin k → W v)
    (hall : Connected g univ) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (s : V)
    (ht : TourBudget g s b)
    (r : Σ v, W v) (c : (Σ v, W v) → (Σ v, W v) → ℝ)
    (hs : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0) (hn : ∀ i j, 0 ≤ c i j)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) (B : V → ℝ)
    (hB : ∀ v, local_bound (a v) (fun x y => c ⟨v,x⟩ ⟨v,y⟩) (B v)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ e, b e * c (external g t a e).1 (external g t a e).2) + ∑ v, B v := by
  classical
  let w := fun e => c (external g t a e).1 (external g t a e).2
  obtain ⟨S, F, he, hc, hle⟩ := priced_parity s hall hb ht w (fun _ => hn _ _)
  obtain ⟨D, hD, p, hconn, hpar, hw⟩ := parity_walk he hc
  obtain ⟨l, hl, hcost⟩ := expanded_walk (g ∘ p) (t ∘ p) a hconn hpar
    r c hs hd htri B hB
  exact ⟨l, hl, hcost.trans (add_le_add ((hw w).trans_le hle) le_rfl)⟩

#print axioms substitution

end
end RailBridge.Join
