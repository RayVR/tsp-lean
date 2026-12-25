import TurnPrice
import ComparisonMargin

/-!
# The comparison forces a loss of common boundaries

Each possible last vertex has its own allowance for a price increase.
A row with a sufficient comparison margin defeats all such allowances
of small total price, in every order of the turns.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] [Nonempty W] {g : E → V × V} {G : E → W × W}
    {u : V} {r : Fin 4 → E} {s : Fin 4} {w : E → ℝ} {x y : E → Bool}
    {γ δ : ℝ} {c m : (E → Bool) → ℝ} {e f : E}

/-- If the ordinary charges and the allowances do not cover the
margin, some last vertex loses all its certificates. Every boundary
with that last vertex fails even at the increased level. -/
theorem LevelCharge.turn_margin
    (h : LevelCharge g G u r s w (fun z => c z + m z - γ) δ)
    (hall : Connected G univ) (hd : ∀ a, m a ≤ if a e = a f then 3 * γ else 0)
    (hx : Parity g x) (hy : Parity g y) (hs : cutState (y ∘ r) = cutState (x ∘ r))
    (he : y e ≠ y f) (T : Finset W) {σ : W → Bool}
    (ht : ∀ v ∉ T, ∀ i ∈ star G v, y i = (x i != σ v))
    {k : W → ℕ} (hk : Function.Injective k) {d : W → ℝ} (hd₀ : ∀ v, 0 ≤ d v)
    (hb : c y + 6 * (∑ v ∈ T.filter (fun v => ∃ u ∈ T, k u < k v), d v) < c x + m x) :
    let B (a : E → Bool) (v : W) (l : ℝ) := ∃ z : W → ZMod 2, z v ≠ 0 ∧
      (∀ u, z u ≠ 0 → u ∈ T ∧ k u ≤ k v) ∧
      ∀ b, ∃ R : E → ZMod 2, (∀ i, l < w i → a i ≠ b → R i = 0) ∧
        ∀ p, (∑ i, R i * Binary.diff G p i) = ∑ u, z u * p u
    ∃ v ∈ T, ∃ l : ℝ, 0 ≤ l ∧ B x v l ∧ ¬ B y v (l + d v) := by
  classical
  intro B
  obtain ⟨a,h₀,hcut,_,hchange⟩ := turn_prices hall h.floor.nonneg T hk
  obtain ⟨F,hF,hlevel⟩ := h.change x y hx hy hs
  rw [hchange x y σ ht F hlevel] at hF
  have hy' := hd y
  rw [if_neg he] at hy'
  let S := T.filter fun v => ∃ u ∈ T, k u < k v

  obtain ⟨v,hv,hgap⟩ : ∃ v ∈ S, a x v + d v < a y v := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    have hle : (∑ v, a y v) ≤ (∑ v, a x v) + ∑ v ∈ S, d v := by
      have heq : (∑ v ∈ S, a y v) = ∑ v, a y v := by
        refine sum_subset (subset_univ _) (fun v _ hv => ?_)
        refine le_antisymm ((hcut y v 0 le_rfl).mpr ?_) (h₀ y v)
        exact fun hT hprev => (hv (mem_filter.mpr ⟨hT,hprev⟩)).elim
      rw [← heq]
      refine (sum_le_sum hn).trans ?_
      rw [sum_add_distrib]
      exact add_le_add (sum_le_univ_sum_of_nonneg (h₀ x)) le_rfl
    change c y + 6 * (∑ v ∈ S, d v) < _ at hb
    linarith only [hF,hy',hle,hb]
  obtain ⟨ht',hp⟩ := mem_filter.mp hv
  refine ⟨v,ht',a x v,h₀ x v,(hcut x v _ (h₀ x v)).mp le_rfl ht' hp,fun hh => ?_⟩
  exact (not_le_of_gt hgap) ((hcut y v _ (add_nonneg (h₀ x v) (hd₀ v))).mpr (fun _ _ => hh))

#print axioms LevelCharge.turn_margin
end
end RailBridge.Paired
