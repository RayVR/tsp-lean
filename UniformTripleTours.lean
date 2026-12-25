import SimpleSplitTours

/-!
# One denominator for all paths of length at least two

For one rotation, the existence of tour distributions along an unbounded
sequence of lengths gives a common multiplier for every length of at least
two. The finite criterion has no length parameter.
-/

namespace RailBridge.Subdivision.Triangles

open Finset LineCore FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {R : Equiv.Perm (I × Bool)}
  (hR : ∀ p, p.1 ≠ (R p).1)
  (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
    4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)

include hR h4

/-- A split cover without repeated edges gives an exact packing at twice the
multiplier. With even edge totals the original multiplier also works. -/
theorem uniform_packing {k : ℕ} (hk : 0 < k) {f : Fin (3*k) → I × Bool → ℕ}
    (hf : SimpleSplit R f) (n : ℕ) :
    ∃ (U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ)
      (m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ),
      TripleWeights U ∧ TripleCounts 1 m ∧ (∀ i j l, 3 * U i j l = m i j l) ∧
      (∀ c, (∀ i j, c i j = c j i) →
        3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) ∧
      ∀ r, used U ∈ convexHull ℝ (TourHull.points r) ∧
        Packed r (2*k) (fun i j l => 2*k * m i j l) ∧
        ((∀ p, Even (∑ j, f j p)) → Packed r k (fun i j l => k * m i j l)) := by
  let a : City I (n+2) := (Classical.arbitrary I,0)
  obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) a R hR h4
  obtain ⟨U,m,hu,hm,hi,ho,_⟩ := rail_triples hR hx hv
  obtain ⟨b,hb,he⟩ := hf.double
  refine ⟨U,m,hu,hm,hi,ho,fun r => ?_⟩
  have hp := packing_of_simple hR r hu hi ho hb he
  refine ⟨?_,hp,packing_of_simple hR r hu hi ho hf⟩
  refine hp.in_hull (rail_card r (by omega)) (by omega) fun i j l => ?_
  simp only [Nat.cast_mul,← hi]
  ring

/-- The row test is necessary and sufficient when the lengths are unbounded. -/
theorem unbounded_iff_simple :
    (∀ N, ∃ n ≥ N, InHull R n) ↔
      ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f := by
  refine ⟨simple_of_unbounded hR,?_⟩
  rintro ⟨k,hk,f,hf⟩ N
  let r : City I (N+2) := (Classical.arbitrary I,0)
  obtain ⟨U,m,hu,_,hi,ho,hp⟩ := uniform_packing hR h4 hk hf N
  exact ⟨N,le_rfl,r,U,m,hu,hi,ho,(hp r).1⟩

/-- A failure at one length of at least two implies failure at all sufficiently
large lengths of the same rotation. -/
theorem eventually_outside {n : ℕ} (h : ¬InHull R n) :
    ∃ N, ∀ m ≥ N, ¬InHull R m := by
  by_contra! hu
  obtain ⟨k,hk,f,hf⟩ := (unbounded_iff_simple hR h4).mp hu
  obtain ⟨U,m,hw,_,hi,ho,hp⟩ := uniform_packing hR h4 hk hf n
  let r : City I (n+2) := (Classical.arbitrary I,0)
  exact h ⟨r,U,m,hw,hi,ho,(hp r).1⟩

#print axioms uniform_packing
#print axioms unbounded_iff_simple
#print axioms eventually_outside

end RailBridge.Subdivision.Triangles
