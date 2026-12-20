import OpenPairAvoid
import OpenPairPick
import OpenPairJoin

/-!
# Price bound for an open root label

The proof selects a set `K` of root edges.
The price sum on `K` is less than or equal to half of the price sum on `rootEdges R r`.
The proof adds that price sum to the fee at the root label.
Then the proof adds `K` to the repair set only when the root label is in `D`.
-/

namespace RailBridge.TwoPort
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {r : I}

private lemma disjoint_rootEdges {B : Finset (I × Bool)}
    (hB : ∀ p ∈ B, p.1 ≠ r ∧ (R p).1 ≠ r) :
    Disjoint B (rootEdges R r) := by
  rw [disjoint_left]
  intro p hpB hpR
  obtain ⟨h1, h2⟩ := hB p hpB
  rcases (mem_filter.mp hpR).2 with h | h
  · exact h1 h
  · exact h2 h

theorem open_prices (hR : ∀ p, p.1 ≠ (R p).1) (B : Finset (I × Bool))
    (hB : ∀ p ∈ B, p.1 ≠ r ∧ (R p).1 ≠ r)
    (hp : ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) → ∀ u : I → ℝ,
      ∃ (D : Finset I) (S H : Finset (I × Bool)),
        (∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1) ∧
        Connected (fun p => (p.1, (R p).1)) (S ∪ H) ∧
        Connected (fun p => (p.1, (R p).1)) (Sᶜ ∪ H) ∧
        (∑ p ∈ H, w p) + (∑ i ∈ D, u i) ≤ (∑ p ∈ B, w p) / 6 + (∑ i, u i) / 3) :
    OpenPrices R r (B ∪ rootEdges R r) := by
  intro w hw u
  obtain ⟨K, hK, hKw⟩ := root_picks hR r w hw
  let c : ℝ := ∑ p ∈ K, w p
  let u' : I → ℝ := fun i => u i + if i = r then c else 0
  obtain ⟨D, S, H, hdeg, hred, hblue, hH, hcost⟩ := avoid_root B hB hp w hw u'
  let K' : Finset (I × Bool) := if r ∈ D then K else ∅
  have hk' : r ∈ D → ∀ t : Bool, (r, t) ∈ K' ∨ R.symm (r, t) ∈ K' := by
    intro hrD
    simpa [K', hrD] using hK
  refine ⟨D, S, H ∪ K', open_root hR hdeg hred hblue hH K' hk', ?_⟩
  have hsumB : ∑ p ∈ B ∪ rootEdges R r, w p = (∑ p ∈ B, w p) + ∑ p ∈ rootEdges R r, w p :=
    sum_union (disjoint_rootEdges hB)
  have hsumD : ∑ i ∈ D, u' i = (∑ i ∈ D, u i) + if r ∈ D then c else 0 := by
    dsimp only [u']
    rw [sum_add_distrib, sum_ite_eq']
  have hsumU : ∑ i, u' i = (∑ i, u i) + c := by
    dsimp only [u']
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ r)]
  have hsumK' : ∑ p ∈ K', w p = if r ∈ D then c else 0 := by
    by_cases hrD : r ∈ D <;> simp [K', c, hrD]
  have hHK : ∑ p ∈ H ∪ K', w p ≤ (∑ p ∈ H, w p) + ∑ p ∈ K', w p := by
    have h1 := sum_union_inter (s₁ := H) (s₂ := K') (f := w)
    have h2 : 0 ≤ ∑ p ∈ H ∩ K', w p := sum_nonneg fun p _ => hw p
    linarith
  linarith

#print axioms open_prices

end RailBridge.TwoPort
