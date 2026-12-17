import FirstClosure
import ReducedTrees
import ShortTrees
import StrictTree
import CanonicalTrees

namespace HalfCuts

open Finset FractionalCuts CutObjectives

/-- Test integer metrics with distinct vertices at positive distance. -/
def BoundedPrices {V : Type} [Fintype V] [DecidableEq V]
    (q : ℕ) (x : V → V → ℝ) : Prop :=
  ∀ c : V → V → ℕ,
    (∀ u, c u u = 0) →
    (∀ u v, u ≠ v → 0 < c u v) →
    (∀ u v, c u v = c v u) →
    (∀ u v w, c u w ≤ c u v + c v w) →
    (∀ u v, c u v ≤ q) →
    ∀ N : ℕ,
      (∀ z : V → V → ℝ, SubtourFeasible z →
        (N : ℝ) < objective (fun u v => (c u v : ℝ)) z) →
      (N + 1 : ℕ) ≤ objective (fun u v => (c u v : ℝ)) x

private theorem objective_neg {V : Type} [Fintype V]
    (c x : V → V → ℝ) :
    objective (fun u v => -c u v) x = -objective c x := by
  unfold objective
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  ring

private theorem first_bounded {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hfirst : FirstClosure x) (q : ℕ) :
    BoundedPrices q x := by
  intro c _ _ hsym _ _ N hlower
  have hbound := hfirst.2 (fun u v => -(c u v : ℤ)) (-(N : ℤ))
    (by intro u v; simp [hsym u v])
    (by
      intro z hz
      have hzlow := hlower z hz
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [objective_neg]
      exact neg_lt_neg hzlow)
  simp only [Int.cast_neg, Int.cast_natCast] at hbound
  rw [objective_neg] at hbound
  exact_mod_cast (show (N : ℝ) + 1 ≤
    objective (fun u v => (c u v : ℝ)) x by linarith)

private theorem bounded_tree {V : Type} [Fintype V] [DecidableEq V]
    {q : ℕ} {x : V → V → ℝ} (hbounded : BoundedPrices q x)
    {k : ℕ} (hk : 0 < k) (M : Multiset (Finset V))
    (hm : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ)
    (he : ∀ a b, Even (lengthSum M a b))
    (hlength : ∀ a b, a ≠ b → 0 < lengthSum M a b ∧ lengthSum M a b ≤ q * (2 * k)) :
    (M.card ⌈/⌉ k : ℕ) ≤ objective (treePrice M k) x := by
  by_cases hM : M = 0
  · subst M
    simp [treePrice, halfDist, lengthSum, objective]
  · have hmpos : 0 < M.card := Multiset.card_pos.mpr hM
    have hceil : 0 < M.card ⌈/⌉ k := by
      by_contra hzero
      have hc : M.card ⌈/⌉ k ≤ 0 := by omega
      have hmzero : M.card = 0 := by
        have := (ceilDiv_le_iff_le_mul hk).1 hc
        simpa using this
      exact hmpos.ne' hmzero
    have hproduct : (M.card ⌈/⌉ k - 1) * k < M.card := by
      by_contra hnot
      have hmle : M.card ≤ k * (M.card ⌈/⌉ k - 1) := by
        simpa [Nat.mul_comm] using Nat.le_of_not_gt hnot
      have hc := (ceilDiv_le_iff_le_mul hk).2 hmle
      omega
    have hmetric := tree_distances hk M he
    simp only [treePrice] at hmetric
    have hzero : ∀ u, halfDist M u u ⌈/⌉ k = 0 := by
      intro u
      exact_mod_cast hmetric.1 u
    have hsymm : ∀ u v, halfDist M u v ⌈/⌉ k = halfDist M v u ⌈/⌉ k := by
      intro u v
      exact_mod_cast hmetric.2.1 u v
    have htriangle : ∀ u v w,
        halfDist M u w ⌈/⌉ k ≤ halfDist M u v ⌈/⌉ k + halfDist M v w ⌈/⌉ k := by
      intro u v w
      exact_mod_cast hmetric.2.2 u v w
    have hpos (a b : V) (hab : a ≠ b) : 0 < halfDist M a b ⌈/⌉ k := by
      by_contra! h
      have ht := (ceilDiv_le_iff_le_mul hk).mp h
      have hv := Nat.even_iff.mp (he a b)
      have := (hlength a b hab).1
      unfold halfDist at ht
      omega
    have hprice : ∀ u v, halfDist M u v ⌈/⌉ k ≤ q := by
      intro u v
      by_cases huv : u = v
      · simp [huv,hzero]
      exact price_bound hk M u v q (hlength u v huv).2
    have hlower : ∀ z : V → V → ℝ, SubtourFeasible z →
        ((M.card ⌈/⌉ k - 1 : ℕ) : ℝ) < objective (treePrice M k) z := by
      intro z hz
      have hcuts := split_floor hz M hm
      have hfloor := tree_floor hz hk M he
      have hproductReal : (((M.card ⌈/⌉ k - 1) * k : ℕ) : ℝ) < M.card := by
        exact_mod_cast hproduct
      push_cast at hproductReal
      nlinarith
    have htest := hbounded (fun u v => halfDist M u v ⌈/⌉ k)
      hzero hpos hsymm htriangle hprice
      (M.card ⌈/⌉ k - 1) (by simpa [treePrice] using hlower)
    simpa [treePrice, Nat.sub_add_cancel hceil] using htest

/-- A distance bound of one plus half the vertex count suffices. -/
theorem first_iff_bounded {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hn : 3 ≤ Fintype.card V) :
    FirstClosure x ↔ BoundedPrices (Fintype.card V / 2 + 1) x := by
  classical
  refine ⟨fun h => first_bounded h _,?_⟩
  intro hbounded
  rw [first_iff_denominators hx hn]
  intro k hk
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  rw [canonical_iff hx hn hk r]
  intro M hm hc he hs hl
  obtain ⟨N,hN,hE,hL,h⟩ := positive_tree hx hn hk r M hm he hs
  apply h
  apply bounded_tree hbounded hk N hN hE
  intro a b hab
  refine ⟨(hL a b hab).1,(hL a b hab).2.trans ?_⟩
  have hd := large_diameter hk r M hm hc hl a b
  have hn' : Fintype.card V - 3 + 4 ≤ (Fintype.card V / 2 + 1) * 2 := by omega
  rw [← Nat.mul_assoc]
  exact (Nat.add_le_add_right hd _).trans (by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hn')

#print axioms first_iff_bounded

/-- A cut weight of 2 + 1/t gives a distance bound of t + 2. -/
theorem first_iff_bounded_slack {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {t : ℕ} (ht : 0 < t)
    (hlarge : ∀ S : Finset V, large S → 2 + (1 : ℝ) / t ≤ cutWeight x S) :
    FirstClosure x ↔ BoundedPrices (t+2) x := by
  classical
  refine ⟨fun h => first_bounded h _,?_⟩
  intro hbounded
  rw [first_iff_denominators hx hn]
  intro k hk
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  rw [reduced_iff hx hn hk r]
  intro M hm _ he hs
  have hp : ∀ S ∈ M, S.Nonempty ∧ S ≠ univ := fun S hS =>
    ⟨(hm S hS).1,fun h => (hm S hS).2 (h.symm ▸ mem_univ _)⟩
  by_contra hfail
  have hslack : ∀ S : Finset V, large S → (1 : ℝ) / (2*t) ≤ slack x S := by
    intro S hS
    rw [show (1 : ℝ) / (2*t) = 1 / t / 2 by ring]
    unfold slack
    linarith [hlarge S hS]
  have hh := (short_tree hx hslack hk M hp he hfail).2
  have hshort : (M.filter large).card ≤ k * (2*t) := by
    rw [one_div,inv_mul_eq_div] at hh
    have ht' : (0 : ℝ) < 2*t := by positivity
    have h := (div_le_iff₀ ht').mp (hh.le.trans (sub_le_self _ (by norm_num)))
    exact_mod_cast h
  obtain ⟨N,hN,hE,hL,h⟩ := positive_tree hx hn hk r M hm he hs
  apply hfail
  apply h
  apply bounded_tree hbounded hk N hN hE
  intro a b hab
  refine ⟨(hL a b hab).1,(hL a b hab).2.trans ?_⟩
  have hb := (length_card (M.filter large) a b).trans hshort
  exact (Nat.add_le_add_right hb _).trans (le_of_eq (by ring))

/-- The same four-distance test applies to all symmetric triple projections. -/
theorem first_iff_bounded_four {V : Type} [Fintype V] [DecidableEq V]
    {U : V → V → V → ℝ} (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    FirstClosure (used U) ↔ BoundedPrices 4 (used U) := by
  apply first_iff_bounded_slack hu.feasible hn (t := 2) (by decide)
  intro S hS
  have h := hu.cut_slack S hS
  unfold slack at h
  norm_num
  linarith

#print axioms first_iff_bounded_slack

#print axioms first_iff_bounded_four

end HalfCuts
