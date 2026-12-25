import CapExchangeTours
import PathExchangeTotals
import RailTripleCover

/-!
# Tours with all counts prescribed by the integral projection

Each edge of the split cover occurs an even number of times. Duplicates
use half of its remaining allowance. A merger uses one of the reserved
rows, independently for each path. The other exchanges pay for the surplus.
-/

namespace RailBridge.Subdivision.Triangles

open Finset LineCore FractionalCuts TSPRealTours

variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ} {R : Equiv.Perm (I × Bool)}

private theorem row_mixture (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    (d : Fin (3*k) → CapRow R) (t : I → ℕ)
    (hjoin : ∀ j, (d j).connected)
    (hu : ∀ i, ∑ j, (d j).u i = 2*k + 2*t i)
    (hx : ∀ p, ∑ j, (d j).x p = k + t p.1)
    (hy : ∀ p, (∑ j, (d j).y p) + t p.1 = k)
    (he : ∀ i s, 2 * ((univ.filter fun j => (d j).exposed i s).filter
      fun j => (d j).x (i,s) + (d j).y (i,s) = 2).card ≤
        (univ.filter fun j => (d j).exposed i s).card) :
    ∃ l : Fin (3*k) → List (City I (n+2)), (∀ j, IsTour r (l j)) ∧
      ∀ c, (∀ u v, c u v = c v u) →
        (∑ j, pathCost c r (l j) r) = k * ((∑ i, (2 * steps c i + skips c i)) +
          ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) := by
  choose S hs hp hcnt using fun i => CapRow.reserve (n := n) d i hR hjoin (hu i)
    (fun b => hx (i,b)) (fun b => hy (i,b)) (he i)
  have hmin (j) : Minimal (fun U => Connected (fun p => (p.1,(R p).1))
      ((univ.filter fun p => (d j).x p + (d j).y p = 1) ∪ U)) ∅ := by
    refine ⟨?_,fun _ _ _ => empty_subset _⟩
    intro g hg
    exact hjoin j g fun p h => hg p (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  choose F hF ht using fun j => (d j).tours hR r ∅ (hmin j) (by simp) (by simp)
    (fun i => S i j) (fun i => hs i j) (fun i t h => ⟨hp i j t h,by simp⟩)
  let M (i) := univ.filter fun j => i ∈ F j
  have hm (i) : (M i).card ≤ (univ.filter fun j => (d j).merges i).card :=
    card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,hF j i (mem_filter.mp hj).2⟩
  choose B hb hcost using fun i => trim_reserve (S i) (fun _ => t i) (M i) (hm i)
    (fun j a ha => (hp i j a ha).1) (hcnt i)
  choose l hl ho using fun j => ht j (fun i => B i j) (fun i => hb i j)
  simp only [sum_empty,add_zero] at ho
  refine ⟨l,hl,fun c hsym => ?_⟩
  simp_rw [fun j => ho j c hsym]
  rw [sum_add_distrib,sum_sub_distrib]
  conv_lhs =>
    lhs
    lhs
    rw [sum_comm]
  conv_lhs =>
    lhs
    rhs
    rw [sum_comm]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_sub_distrib,← sum_add_distrib,Fintype.sum_prod_type,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hmer : (∑ j, if i ∈ F j then shift R c i 0 else 0) = (M i).card * shift R c i 0 := by
    rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
  rw [hmer,hcost i (shift R c i),← mul_sum]
  have h := CapRow.total d i (hu i) (fun b => hx (i,b)) (fun b => hy (i,b)) c hsym
  linarith

/-- For any path length of at least two, an even total at each cap edge
suffices at the original multiplier. -/
theorem packing_of_simple (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    {U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ}
    {m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ}
    (hu : TripleWeights U) (hi : ∀ i j l, 3 * U i j l = m i j l)
    (ho : ∀ c, (∀ i j, c i j = c j i) →
      3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
        ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p))))
    {f : Fin (3*k) → I × Bool → ℕ} (hf : SimpleSplit R f) (he : ∀ p, Even (∑ j, f j p)) :
    Packed r k (fun i j l => k * m i j l) := by
  obtain ⟨d,t,hjoin,hd,hx,hy,hb⟩ := cap_rows hR hf he
  obtain ⟨l,hl,hc⟩ := row_mixture hR r d t hjoin hd hx hy hb
  exact pack_of_tours hu hi l hl fun c hs => by rw [hc c hs,ho c hs]

/-- The parity of each edge total matters for fixed counts.
The necessity proof needs a path longer than the multiplier. -/
theorem packing_iff_simple (hR : ∀ p, p.1 ≠ (R p).1) (r : City I (n+2))
    {U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ}
    {m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ}
    (hu : TripleWeights U) (hi : ∀ i j l, 3 * U i j l = m i j l)
    (ho : ∀ c, (∀ i j, c i j = c j i) →
      3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
        ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p))))
    (hk : k < n+2) :
    Packed r k (fun i j l => k * m i j l) ↔
      ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f ∧ ∀ p, Even (∑ j, f j p) := by
  refine ⟨simple_of_packing hR hu hi ho hk,?_⟩
  rintro ⟨f,hf,he⟩
  exact packing_of_simple hR r hu hi ho hf he

#print axioms packing_of_simple
#print axioms packing_iff_simple

end RailBridge.Subdivision.Triangles
