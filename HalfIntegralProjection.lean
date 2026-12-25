import QuarticOrientation
import UnitClosure
import PackingBound
import SharpPaths
import TripleWalks

/-!
# One integral triple projection for all metrics on a half-integral point

Give each edge copy in `2x` a direction.
Each tail and its two heads give one triple.
For two arcs of total cost `L`, the triangle inequality gives a perimeter of at most `2L`.
-/

namespace FractionalCuts
open Finset RailBridge RailBridge.Paired RailBridge.Subdivision

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem directed_integral (f k : V → V) (i j l : V) :
    ∃ n : ℕ, 3 * directedTriples f k i j l = n := by
  have hi (a b d : V) : ∃ n : ℕ, directedTurns f k a b d = n := by
    unfold directedTurns
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  obtain ⟨a,ha⟩ := hi i j l
  obtain ⟨b,hb⟩ := hi j i l
  obtain ⟨d,hd⟩ := hi l j i
  refine ⟨a+b+d,?_⟩
  rw [directedTriples,symmetrizeTurns,ha,hb,hd,Nat.cast_add,Nat.cast_add]
  ring

/-- Each half-integral input admits one projection in the full first closure.
Its cost is at most four thirds of the input cost for each metric.
Each exact packing gives a walk budget with the same multiplier. -/
theorem half_integral_projection {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = m) (hn : 3 ≤ Fintype.card V) :
    ∃ (U : V → V → V → ℝ) (m : V → V → V → ℕ), TripleWeights U ∧ TripleCounts 1 m ∧
      (∀ i j l, 3 * U i j l = m i j l) ∧
      HalfCuts.FirstClosure (used U) ∧
      (∀ (r : V) (k : ℕ), Packed r k (fun i j l => k * m i j l) → WalkBudget x k) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
        (∀ i j l, c i l ≤ c i j + c j l) →
        objective c (used U) ≤ 4/3 * objective c x := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨E,_,g,hg,hl,rfl⟩ := half_quartic hx hh
  obtain ⟨f,k,hd,hdeg,hex,hcost⟩ := hg.successors hl hn
  have hu := directed_triples_weights f k hd hdeg hex
  choose m hm using directed_integral f k
  have h1 : TripleCounts 1 m := hu.counts (by decide) (by simpa using hm)
  refine ⟨_,m,hu,h1,hm,hu.unit_first hn (directed_integral f k),?_,fun c hc ht => ?_⟩
  · intro r q hp
    refine hp.walk_budget hn f k (fun i => (hd i).2.2)
      (triangle_counts hu hm f k (directed_triples_objective f k hd hdeg hex)) hx ?_
    intro c hc
    rw [graphPoint_cost 4 g c hc, hcost c hc]
    push_cast
    ring
  rw [directed_triples_objective f k hd hdeg hex c hc,graphPoint_cost 4 g c hc,← hcost c hc]
  have hle : (∑ i, (c i (f i) + c i (k i) + c (f i) (k i))) ≤
      2 * ∑ i, (c i (f i) + c i (k i)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    linarith [ht (f i) i (k i),hc (f i) i]
  push_cast
  linarith

#print axioms half_integral_projection

open TSPRealTours TourHull

/-- Tour hull inclusion for integral triples suffices for the half-integral four-thirds bound. -/
theorem half_four_thirds_of_unit_hull {r : V} (hn : 3 ≤ Fintype.card V)
    (h : ∀ U : V → V → V → ℝ, TripleWeights U → (∀ i j l, ∃ m : ℕ, 3 * U i j l = m) →
      used U ∈ convexHull ℝ (points r))
    {x : V → V → ℝ} (hx : SubtourFeasible x) (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = m)
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) (ht : ∀ i j l, c i l ≤ c i j + c j l) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x := by
  obtain ⟨U,m,hu,_,hm,_,_,hc⟩ := half_integral_projection hx hh hn
  obtain ⟨l,hl,hle⟩ := tour_at_most_average (h U hu fun i j l => ⟨m i j l,hm i j l⟩) c hs
  exact ⟨l,hl,hle.trans (hc c hs ht)⟩

open RegularPaths

/-- Three regular paths force the factor even if the output can use real triple weights. -/
theorem half_projection_lower {r : ℝ} (hr : r < 4/3) :
    ∃ p : ℕ, 1 ≤ p ∧ IsLPOptimum (price (k := 3) (p := p)) point ∧
      (∀ i j : City 3 p, ∃ m : ℕ, 2 * point i j = m) ∧
      ∀ U : City 3 p → City 3 p → City 3 p → ℝ, TripleWeights U →
        r * objective (price (k := 3) (p := p)) point < objective price (used U) := by
  obtain ⟨p,hp,hx,hbound⟩ := paths_approach (k := 3) (r := r) le_rfl
    (by decide) (by norm_num; linarith)
  refine ⟨p,hp,hx,?_,fun U hu => hbound _ hu.joint.2.1⟩
  intro i j
  refine ⟨(if i.1 = j.1 then
    if i.2.val+1 = j.2.val ∨ j.2.val+1 = i.2.val then 2 else 0
    else (if i.2 = 0 ∧ j.2 = 0 then 1 else 0) +
      (if i.2 = Fin.last p ∧ j.2 = Fin.last p then 1 else 0)),?_⟩
  unfold point vertical row
  split_ifs <;> norm_num

#print axioms half_four_thirds_of_unit_hull
#print axioms half_projection_lower
end FractionalCuts
