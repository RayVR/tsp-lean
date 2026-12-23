import ManyPairs.LocalBounds
import ManyPairs.LocalLaw
import ManyPairs.LocalCuts

/-!
# Exact frequencies from local tests on quartic atoms
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

variable {J : Type} [Fintype V] [Fintype J] [DecidableEq J]
    {k : ℕ} {p : E → ℕ} {z : J → ℕ} {v : J → V} {M : J → Finset E}

/-- Each physical edge has rate between one sixth and five sixths.
Each prescribed pair has separation between one third and two thirds. -/
theorem local_six_rates (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hk : 0 < k)
    (hp : ∀ e, k ≤ 6 * p e ∧ 6 * p e ≤ 5 * k)
    (hz : ∀ j, k ≤ 3 * z j ∧ 3 * z j ≤ 2 * k)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v)
    (hr : ∀ x, (∀ j, v j ≠ x) → LocalParity k p (star g x))
    (ht : ∀ j, PairTriangle k p (M j) (z j) ∧
      PairTriangle k p (star g (v j) \ M j) (z j)) :
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (k*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * z j := by
  have hz' (j) : z j ≤ k := by have := hz j; omega
  apply split_cut_rates hl hk (fun e => by have := hp e; omega) hz' hm hv
  intro f hf
  rcases split_cut_or_star hg hl h6 hn v M hm hv f hf with hbig | ⟨x,hx⟩ | ⟨x,hx⟩
  · apply local_of_sum _ _ hbig
    intro e
    rcases e with e|j
    · simp only [Sum.elim_inl,mul_one]
      have := hp e
      omega
    · simp only [Sum.elim_inr]
      have := hz j
      omega
  · rw [hx]
    exact split_local hl hg hm hv hr ht x
  · rw [hx]
    exact (all_local hg hm hz' hr ht x).left z

#print axioms local_six_rates

/-- These local conditions are also necessary. -/
theorem local_rates_iff (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (hk : 0 < k)
    (hp : ∀ e, k ≤ 6 * p e ∧ 6 * p e ≤ 5 * k)
    (hz : ∀ j, k ≤ 3 * z j ∧ 3 * z j ≤ 2 * k)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v) :
    ((∀ x, (∀ j, v j ≠ x) → LocalParity k p (star g x)) ∧
      ∀ j, PairTriangle k p (M j) (z j) ∧ PairTriangle k p (star g (v j) \ M j) (z j)) ↔
    ∃ q : ℕ, 0 < q ∧ ∃ X : Fin (k*q) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) ∧
      ∀ j, (∑ i, if Odd (X i ∩ M j).card then 1 else 0) = q * z j := by
  constructor
  · rintro ⟨hr,ht⟩
    exact local_six_rates hg hl h6 hn hk hp hz hm hv hr ht
  · rintro ⟨q,hq,X,he,hf,ho⟩
    obtain ⟨hr,ht⟩ := local_necessary hg (fun e => by have := hp e; omega) hm hq X he hf ho
    exact ⟨fun x _ => hr x,ht⟩

#print axioms local_rates_iff

end
end RailBridge.Paired
