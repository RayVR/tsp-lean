import PackingBound
import ScaledPacking
import IndecomposableTriples
import ExtremeDenominator
import ExtremeHull

/-!
# A reduction to integer triple counts

The decomposition hypothesis applies to all positive denominators.
The metric cost bound then holds on the full real subtour polytope.
-/

namespace FractionalCuts
open Finset TSPRealTours TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {r : V}

/-- The determinant bound restricts the denominators for a test of hull membership. -/
theorem triple_hull_iff_bounded (r : V) (hn : 3 ≤ Fintype.card V) :
    (∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r)) ↔
    ∀ (q : ℕ) (m : V → V → V → ℕ), q ≤ (Fintype.card V ^ 3).factorial →
      TripleCounts q m →
      ∃ t : ℕ, 0 < t ∧ Packed r (t*q) (fun i j l => t * m i j l) := by
  constructor
  · exact fun h _ _ _ hm => hm.scaled_packing r (h _ hm.weights)
  intro h
  apply extreme_triples_suffice r
  intro U he
  have hu : TripleWeights U := he.1
  obtain ⟨q,hq,hb,huq⟩ := extreme_tripleWeights_denominator he
  choose m hm using huq
  obtain ⟨t,ht,hpack⟩ := h q m hb (hu.counts hq hm)
  refine hpack.in_hull hn (Nat.mul_pos ht hq) ?_
  intro i j l
  rw [Nat.cast_mul,Nat.cast_mul,← hm]
  ring

#print axioms triple_hull_iff_bounded

/-- Each integer system can have its own positive multiplier. -/
theorem triple_hull_iff_scaled (r : V) (hn : 3 ≤ Fintype.card V) :
    (∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r)) ↔
    ∀ (q : ℕ) (m : V → V → V → ℕ), TripleCounts q m →
      ∃ t : ℕ, 0 < t ∧ Packed r (t*q) (fun i j l => t * m i j l) := by
  exact ⟨fun h _ _ hm => hm.scaled_packing r (h _ hm.weights),
    fun h => (triple_hull_iff_bounded r hn).mpr (fun q m _ => h q m)⟩

#print axioms triple_hull_iff_scaled

/-- For a fixed vertex set, one multiplier suffices for all denominators.
The multiplier need not equal one. -/
theorem triple_hull_iff_uniform (r : V) (hn : 3 ≤ Fintype.card V) :
    (∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r)) ↔
    ∃ t : ℕ, 0 < t ∧ ∀ (q : ℕ) (m : V → V → V → ℕ), TripleCounts q m →
      Packed r (t*q) (fun i j l => t * m i j l) := by
  rw [triple_hull_iff_scaled r hn]
  constructor
  · intro h
    let A := {z : ℕ × (V → V → V → ℕ) | IndecomposableTriples z.1 z.2}
    letI : Fintype A := finite_indecomposable_triples.fintype
    choose d hd hp using fun z : A => h z.val.1 z.val.2 z.property.1
    let t := ∏ z : A, d z
    refine ⟨t,prod_pos (fun z _ => hd z),pack_indecomposables r t ?_⟩
    intro q m hm
    let z : A := ⟨(q,m),hm⟩
    have hv : d z ∣ t := dvd_prod_of_mem d (mem_univ z)
    obtain ⟨b,hb⟩ := hv
    have hp' : Packed r (d z*q) (fun i j l => d z * m i j l) := hp z
    rw [hb,mul_comm (d z)]
    simpa only [mul_assoc] using hp'.multiply b
  rintro ⟨t,ht,h⟩ q m hm
  exact ⟨t,ht,h q m hm⟩

#print axioms triple_hull_iff_uniform

/-- The integer packing hypothesis implies the full tour hull inclusion. -/
theorem TriplePacking.hull (h : TriplePacking r) (hn : 3 ≤ Fintype.card V) :
    ∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r) :=
  extreme_triples_suffice r fun _ hu => by
    obtain ⟨q,hq,_,hm⟩ := extreme_tripleWeights_denominator hu
    exact h.rational_hull hn hu.1 ⟨q,hq,hm⟩

/-- A decomposition for all denominators suffices for the four-thirds bound. -/
theorem TriplePacking.four_thirds (h : TriplePacking r) (hn : 3 ≤ Fintype.card V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (c : V → V → ℝ) (hs : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x :=
  four_thirds_of_triple_hull hn (h.hull hn) hx c hs ht

#print axioms TriplePacking.hull
#print axioms TriplePacking.four_thirds
end
end FractionalCuts
