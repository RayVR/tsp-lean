import TriangleRailCost

/-!
# Saturation at a sharp load

Each rail has a load budget. If the total cost equals the budget,
the cost of each rail equals its upper bound. The cap loads are then equal.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

/-- A lower bound on each walk gives a lower bound on capacity.
Equality forces an integral cap load. -/
theorem railPrice_saturation (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    {L : ℕ}
    (hL : ∀ f : City I n → City I n → ℕ, (∀ u v, f u v = f v u) →
      (∀ u v, 0 < f u v → 0 < x u v) →
      (∀ g, PathSubtour.Nonconstant g → 2 ≤ railCut f g ∧ Even (railCut f g)) →
      L ≤ ∑ i, railPrice R f i)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (hw : WalkPacking x m C) :
    (m : ℝ) * L ≤ Fintype.card I * (C * (n + 2)) ∧
      ((m : ℝ) * L = Fintype.card I * (C * (n + 2)) → ∃ a : ℕ, C = 2 * a) := by
  obtain ⟨F,hs,hcut,hload,hsupp,_⟩ :=
    walkPacking_localRailBounds hn hsize hR hsep hv hx hw
  let A (i : I) : ℝ := ((∑ j, railPrice R (F j) i : ℕ) : ℝ)
  have hlo : (m : ℝ) * L ≤ ∑ i, A i := by
    simp only [A, ← Nat.cast_sum]
    rw [sum_comm]
    have h := sum_le_sum (s := univ) fun j _ => hL _ (hs j) (hsupp j) (hcut j)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact_mod_cast h
  have hu := railPrice_upper hn hsize hR hsep hv hx hC F hload
  have hub : ∀ i ∈ univ, A i ≤ C * (n + 2) := fun i _ => (hu i).1
  have ht := sum_le_sum hub
  have he : ∑ _ : I, C * ((n : ℝ) + 2) = Fintype.card I * (C * (n + 2)) := by simp
  rw [← he]
  refine ⟨hlo.trans ht,fun eq => (hu r.1).2 ?_⟩
  exact (sum_eq_sum_iff_of_le hub).mp (le_antisymm ht (eq ▸ hlo)) r.1 (mem_univ _)

#print axioms railPrice_saturation

end

end RailBridge.Subdivision
