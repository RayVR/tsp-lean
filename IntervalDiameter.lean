import IntervalCover
import ActiveNeighbors
import IntervalCount
import TreeMetric

/-!
# Intervals for a residual price of zero

Use the distances from one label as coordinates on a line.
A label has radius equal to the absolute value of its adjustment.
Each interval at a positive adjustment lies in the intervals of all its
neighbors of price zero. The neighbor count bounds the length of the union.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

omit [DecidableEq V] in
private theorem signed_radii (q b : V → ℕ)
    (w : V → ℕ) (hr : ∀ v, w v = 2*(max (q v) (b v) - min (q v) (b v))) :
    (∑ v, w v) + 2 * ∑ v, q v = 2 * ∑ v, b v + 2*(∑ v ∈ univ.filter (fun v => b v < q v), w v) := by
  have hp (v) (_ : v ∈ (univ : Finset V)) :
      w v + 2*q v = 2*b v + 2*(if b v < q v then w v else 0) := by
    have := hr v
    split <;> omega
  have hh := sum_congr rfl hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at hh
  exact hh

/-- Connectivity and the active neighbor count bound each distance.
No order on the two radius sums is necessary. -/
theorem interval_diameter_of_counts
    (L : Multiset (Finset V)) (q b : V → ℕ) (f : V → V → ℕ)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ i ∈ S, ∃ j ∉ S, f i j = 0)
    (hz : ∀ i j, f i j = 0 → lengthSum L i j + q i + q j ≤ b i + b j)
    (B : Finset V)
    (hactive : ∀ A : Finset V,
      let P := univ.filter fun v => b v < q v
      (∀ i ∈ A ∩ P, ∀ j, i ≠ j → f i j = 0 → j ∈ A ∧ j ∉ P) →
      2 * (A ∩ P).card + (if A.Nonempty then 1 else 0) ≤ A.card + (A ∩ B).card)
    (i j : V) :
    let rad := fun v => max (q v) (b v) - min (q v) (b v)
    lengthSum L i j + rad i + rad j + 2 * ∑ v, q v ≤
      2 * ∑ v, b v + 2 * ∑ v ∈ B, rad v := by
  intro rad
  let P := univ.filter fun v => b v < q v
  let K := ∑ v, rad v
  let x := fun v => K + lengthSum L i v
  let l := fun v => x v - rad v
  let r := fun v => x v + rad v
  have hrad (v) : rad v ≤ x v :=
    (single_le_sum (f := rad) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
      (Nat.le_add_right K _)
  have hx (a c) : x c ≤ x a + lengthSum L a c := by
    unfold x
    rw [add_assoc]
    exact Nat.add_le_add_left (lengthSum_triangle L i a c) _
  have hlink (a c) (h : f a c = 0) : l c ≤ r a := by
    have ht := hx a c
    have hh := hz a c h
    unfold l r rad
    omega
  have hc (t) : 2 * (activeIntervals l r t ∩ P).card +
      (if (activeIntervals l r t).Nonempty then 1 else 0) ≤
      (activeIntervals l r t).card + (activeIntervals l r t ∩ B).card := by
    apply hactive
    intro a ha c _ h
    have hap : b a < q a := (mem_filter.mp (mem_inter.mp ha).2).2
    have hat : l a ≤ t ∧ t < r a := (mem_filter.mp (mem_inter.mp ha).1).2
    have hh := hz a c h
    have ht := hx a c
    have ht' := hx c a
    rw [length_symm L c a] at ht'
    have hra := hrad a
    have hrc := hrad c
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun hp => ?_⟩
    · unfold l r rad at hat ⊢
      unfold rad at hra hrc
      omega
    · have := (mem_filter.mp hp).2
      omega
  have hcov (t : ℕ) (hl : l i ≤ t) (hr : t < r j) : (activeIntervals l r t).Nonempty := by
    obtain ⟨v,hv⟩ := covers_between l r f hconn
      hlink i j t hl hr
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have hcount := interval_count l r P B hc hcov
  have hlen (v) : r v - l v = 2 * rad v := by
    have := hrad v
    unfold l r
    omega
  have hw := signed_radii q b (fun v => r v - l v) hlen
  have hB : (∑ v ∈ B, (r v - l v)) = 2 * ∑ v ∈ B, rad v := by
    simp_rw [hlen]
    rw [mul_sum]
  rw [hB] at hcount
  have hii : lengthSum L i i = 0 := by simp [lengthSum,across]
  have hl : l i + rad i = x i := Nat.sub_add_cancel (hrad i)
  have hr : r j = x j + rad j := rfl
  unfold x at hl hr
  change (∑ v, (r v - l v)) + 2 * ∑ v, q v =
    2 * ∑ v, b v + 2 * ∑ v ∈ P, (r v - l v) at hw
  omega

/-- The distance plus the two radii is at most two times the price deficit.
For equal sides, add the width of one interval to the bound. -/
theorem interval_diameter (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (L : Multiset (Finset V)) (q b : V → ℕ)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (hf : objective (fun i j => (f i j:ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x → 1 < objective (fun i j => (f i j:ℝ)) x)
    (hz : ∀ i j, f i j = 0 → lengthSum L i j + q i + q j ≤ b i + b j)
    (u : ℕ) (hsum : (∑ v, b v) = (∑ v, q v) + u)
    (z i j : V) :
    let rad := fun v => max (q v) (b v) - min (q v) (b v)
    let P := univ.filter fun v => b v < q v
    lengthSum L i j + rad i + rad j ≤
      2*u + if 2*P.card = Fintype.card V then 2*rad z else 0 := by
  intro rad P
  let B : Finset V := if 2*P.card = Fintype.card V then {z} else ∅
  have hd := interval_diameter_of_counts L q b f
    (low_price_connected hu.feasible f hfs hf) hz B
    (fun A h => active_neighbors hu hn f hfs hf hlow A P z h) i j
  have hB : 2 * (∑ v ∈ B, rad v) =
      if 2*P.card = Fintype.card V then 2*rad z else 0 := by
    unfold B
    split <;> simp
  change lengthSum L i j + rad i + rad j + 2 * ∑ v, q v ≤
    2 * ∑ v, b v + 2 * ∑ v ∈ B, rad v at hd
  rw [hsum, hB] at hd
  omega

#print axioms interval_diameter_of_counts
#print axioms interval_diameter


end
end HalfCuts
