import JoinSubstitution
import DirectedProjection

/-!
# Metric bounds on a graph and its expansion

One implication uses the local graphs. For the other implication, set each internal distance to zero.
Project the tour to the base graph.
-/

namespace RailBridge.Join

open Finset TSPRealTours

noncomputable section

variable {k : ℕ} [NeZero k] {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {W D : V → Type} [∀ v, Fintype (W v)]
    [∀ v, DecidableEq (W v)] [∀ v, Fintype (D v)] [Nontrivial (Σ v, W v)]
    {g : E → V × V}

theorem substitution_iff (t : E → Fin k × Fin k)
    (d : ∀ v, D v → W v × W v) (a : ∀ v, Fin k → W v)
    (hall : Connected g univ) (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (B : ∀ v, D v → ℝ)
    (hB : ∀ v (c : W v → W v → ℝ), (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j l, c i l ≤ c i j + c j l) →
      local_bound (a v) c (∑ e, B v e * c (d v e).1 (d v e).2))
    (r : Σ v, W v) :
    TourBudget g r.1 b ↔
    TourBudget (expansion g t W D d a) r (Sum.elim b (fun e => B e.1 e.2)) := by
  constructor
  · intro ht c hs hd hn htri
    let cost := fun v (x y : W v) => c ⟨v,x⟩ ⟨v,y⟩
    let R := fun v => ∑ e, B v e * cost v (d v e).1 (d v e).2
    have hr (v : V) : local_bound (a v) (cost v) (R v) :=
      hB v (cost v) (fun _ _ => hs _ _) (fun _ => hd _) (fun _ _ => hn _ _)
        (fun _ _ _ => htri _ _ _)
    obtain ⟨l, hl, hcost⟩ := substitution g t a hall b hb r.1 ht r c hs hd hn htri R hr
    refine ⟨l, hl, ?_⟩
    simpa only [Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr,
      expansion, cost, R] using hcost
  · intro ht c hs hd hn htri
    let C := fun u v : Σ i, W i => c u.1 v.1
    obtain ⟨l, hl, hc⟩ := ht C (fun _ _ => hs _ _) (fun _ => hd _)
      (fun _ _ => hn _ _) (fun _ _ _ => htri _ _ _)
    have hsurj : Function.Surjective (Sigma.fst : (Σ i, W i) → V) :=
      fun v => ⟨⟨v, a v 0⟩, rfl⟩
    obtain ⟨m, hm, hle⟩ := DirectedProjection.exists_shortcut_tour _ hsurj c htri hl
    refine ⟨m, hm, hle.trans ?_⟩
    simpa only [C, Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr,
      expansion, external, hd, mul_zero, sum_const_zero, add_zero] using hc

theorem uniform_substitution_iff (t : E → Fin k × Fin k)
    (d : ∀ v, D v → W v × W v) (a : ∀ v, Fin k → W v)
    (hall : Connected g univ) {q : ℝ} (hq : 0 ≤ q)
    (hB : ∀ v (c : W v → W v → ℝ), (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j l, c i l ≤ c i j + c j l) →
      local_bound (a v) c (q * ∑ e, c (d v e).1 (d v e).2))
    (r : Σ v, W v) :
    TourBudget g r.1 (fun _ => q) ↔
    TourBudget (expansion g t W D d a) r (fun _ => q) := by
  have hh := substitution_iff t d a hall (fun _ => q) (fun _ => hq)
    (fun _ _ => q) (by simpa only [mul_sum] using hB) r
  have heq : (Sum.elim (fun _ : E => q) (fun _ : Σ v, D v => q)) = fun _ => q := by
    funext i
    cases i <;> rfl
  rwa [heq] at hh

#print axioms substitution_iff
#print axioms uniform_substitution_iff

end
end RailBridge.Join
