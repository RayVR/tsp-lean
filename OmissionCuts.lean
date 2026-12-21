import MeanOmissions
import ShoreDensity

/-!
# A cut test for the mean of the omitted edges

A share of a total allowance of two can pay for a cut deficit on either shore.
-/

namespace RailBridge.Uniform

open Finset

/-- The omitted edges need to cross the cuts of `W` only in the mean. -/
theorem omission_cuts {V E I : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype I]
    (r : V) (g : E → V × V) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (X : I → Finset E) (hc : ∀ i, Connected g (X i)) (he : ∀ i, EvenState g (X i))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (W : Finset V) (hne : W.Nonempty) (hd : ∀ i, (X i)ᶜ ⊆ inside g W)
    (hi : ∀ e, (g e).1 ∉ W → (g e).2 ∈ W)
    (h4 : ∀ v ∉ W, (border g {v}).card = 4)
    (a : V → ℝ) (ha : ∑ v ∈ W, a v ≤ 2)
    (hcuts : ∀ U : Finset V, (W ∩ U).Nonempty → ¬ W ⊆ U →
      2 ≤ (∑ i, p i * (((X i)ᶜ ∩ border g U).card : ℝ)) + ∑ v ∈ W.filter (· ∈ U), a v) :
    TourBudget g r (fun _ => 2 / 3) := by
  let D := fun i => (X i)ᶜ
  have hp' (e) : 0 ≤ Use p D e := sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl
  apply mean_omissions r g hl X hc he p hp h1 W hne hd hi h4
  intro t
  have hb := shore_density g W (Use p D) hp' a ha
    (fun U hU hn => by rw [use_sum]; exact hcuts U hU hn) t
  rw [← sum_filter, use_sum] at hb
  have hg (i) : D i ∩ (univ.filter fun e => t (g e).1 ≠ t (g e).2) =
      (X i)ᶜ.filter fun e => t (g e).1 ≠ t (g e).2 := by
    ext e
    simp [D]
  simp_rw [hg] at hb
  exact hb

#print axioms omission_cuts

end RailBridge.Uniform
