import RailShortcutCuts
import SplitLimit
import ScaledPacking

/-!
# Split covers without repeated edges

Each exact packing gives a connected even subset of the cap edges in each row.
At a multiplier below the path length these subsets satisfy the full split quotas.
Tour hull membership for arbitrarily long paths also suffices. The multiplier
can then depend on the length.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts LineCore

variable {I : Type} [Fintype I] [DecidableEq I] {k n : ℕ} {R : Equiv.Perm (I × Bool)}

/-- A row is a connected even subset. Each label has odd incidence on its
first port in at least two thirds of the rows. -/
def LineCore.SimpleSplit (R : Equiv.Perm (I × Bool)) (f : Fin (3*k) → I × Bool → ℕ) : Prop :=
    (∀ j i, Even (∑ e ∈ incident R i, f j e)) ∧ OddQuota R f ∧
    (∀ j, Connected (fun p => (p.1,(R p).1)) (univ.filter fun p => 0 < f j p)) ∧
    (∀ j p, f j p ≤ 1) ∧ (∀ p, (∑ j, f j p) ≤ 2*k)

theorem LineCore.SimpleSplit.splitCover {f : Fin (3*k) → I × Bool → ℕ}
    (h : SimpleSplit R f) : SplitCover R k := by
  obtain ⟨he,ho,hc,hf,hb⟩ := h
  exact ⟨f,he,ho,hc,fun j p => (hf j p).trans (by decide),hb⟩

/-- Two copies preserve the quotas and make all totals even. -/
theorem LineCore.SimpleSplit.double {f : Fin (3*k) → I × Bool → ℕ}
    (h : SimpleSplit R f) :
    ∃ b : Fin (3*(2*k)) → I × Bool → ℕ, SimpleSplit R b ∧ ∀ p, Even (∑ j, b j p) := by
  let e : Fin (3*(2*k)) ≃ Fin (3*k) × Bool := Fintype.equivOfCardEq (by simp; omega)
  have hsum (d : Fin (3*k) → ℕ) : (∑ j, d (e j).1) = 2 * ∑ j, d j := by
    rw [e.sum_comp (fun p => d p.1),Fintype.sum_prod_type]
    simp [two_mul,sum_add_distrib]
  obtain ⟨he,ho,hc,hf,hb⟩ := h
  refine ⟨fun j => f (e j).1,⟨fun j => he _,?_,fun j => hc _,fun j => hf _,?_⟩,?_⟩
  · intro i
    have hi := ho i
    rw [card_filter] at hi ⊢
    rw [hsum (fun j => if Odd (∑ p ∈ side R (i,false), f j p) then 1 else 0)]
    omega
  · intro p
    rw [hsum (fun j => f j p)]
    have := hb p
    omega
  · intro p
    rw [hsum (fun j => f j p)]
    exact even_two_mul _

namespace Triangles

/-- At a multiplier below the path length, removal of all double counts
preserves the full odd quota. -/
theorem simple_of_packing (hR : ∀ p, p.1 ≠ (R p).1) {r : City I (n+2)}
    {U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ}
    {m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ}
    (hu : TripleWeights U) (hi : ∀ i j l, 3 * U i j l = m i j l)
    (ho : ∀ c, (∀ i j, c i j = c j i) →
      3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
        ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p))))
    (hk : k < n+2) (hp : Packed r k (fun i j l => k * m i j l)) :
    ∃ b : Fin (3*k) → I × Bool → ℕ, SimpleSplit R b ∧ ∀ p, Even (∑ j, b j p) := by
  obtain ⟨b,he,hc,hb,hs,hev,hq⟩ := odd_projection hR hu hi ho hp
  refine ⟨b,⟨he,?_,hc,hb,hs⟩,hev⟩
  intro i
  obtain ⟨t,ht,hl⟩ := hq i
  have hz : t = 0 := by
    by_contra! h
    exact (not_le.mpr hk) ((Nat.le_mul_of_pos_right (n+2) (Nat.pos_of_ne_zero h)).trans ht)
  rw [hz] at hl
  have := parity_load (fun j => ∑ p ∈ side R (i,false), b j p)
  omega

/-- Some integral system with the specified edge table has a tour distribution.
The path length is `n+2`. The root can depend on the length. -/
def InHull (R : Equiv.Perm (I × Bool)) (n : ℕ) : Prop :=
  ∃ (r : City I (n+2)) (U : City I (n+2) → City I (n+2) → City I (n+2) → ℝ)
      (m : City I (n+2) → City I (n+2) → City I (n+2) → ℕ),
    TripleWeights U ∧ (∀ i j l, 3 * U i j l = m i j l) ∧
    (∀ c, (∀ i j, c i j = c j i) →
      3 * objective c (used U) = (∑ i, (2 * steps c i + skips c i)) +
        ∑ p, (c (tip _ p) (tip _ (R p)) + c (inner n p) (tip _ (R p)))) ∧
    used U ∈ convexHull ℝ (TourHull.points r)

/-- The systems on arbitrarily long paths need no common denominator. -/
theorem simple_of_unbounded (hR : ∀ p, p.1 ≠ (R p).1)
    (h : ∀ N, ∃ n ≥ N, InHull R n) :
    ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f := by
  apply split_limit (R := R) 1
  intro N _
  obtain ⟨n,hn,r,U,m,hu,hi,ho,ht⟩ := h N
  have hm : TripleCounts 1 m := hu.counts (by decide) (by simpa using hi)
  have he : (fun i j l => (m i j l : ℝ) / (3 * (1 : ℕ) : ℝ)) = U := by
    funext i j l
    rw [← hi]
    push_cast
    ring
  obtain ⟨q,hq,_,hp⟩ := hm.bounded_multiplier r (by rw [he]; exact ht)
  rw [mul_one] at hp
  obtain ⟨b,hd,hc,hb,hs,_,hq'⟩ := odd_projection hR hu hi ho hp
  refine ⟨q,hq,b,hd,hc,hb,hs,fun i => ?_⟩
  obtain ⟨t,ht',hl⟩ := hq' i
  exact ⟨t,(Nat.mul_le_mul_right t (show N ≤ n+2 by omega)).trans ht',hl⟩

/-- Each such rotation tests the integral tour hull conjecture. -/
theorem simple_of_integral_hull [Nonempty I] (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (U : V → V → V → ℝ), TripleWeights U → (∀ i j l, ∃ m : ℕ, 3 * U i j l = m) →
        used U ∈ convexHull ℝ (TourHull.points r)) :
    ∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SimpleSplit R f := by
  apply simple_of_unbounded hR
  intro n
  let r : City I (n+2) := (Classical.arbitrary I,0)
  obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) r R hR h4
  obtain ⟨U,m,hu,_,hi,ho,_⟩ := rail_triples hR hx hv
  exact ⟨n,le_rfl,r,U,m,hu,hi,ho,h _ (rail_card r (by omega)) r U hu
    fun i j l => ⟨m i j l,hi i j l⟩⟩

#print axioms simple_of_packing
#print axioms simple_of_unbounded
#print axioms simple_of_integral_hull

end Triangles
end RailBridge.Subdivision
