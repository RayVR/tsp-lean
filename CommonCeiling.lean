import DenominatorDescent
import IntervalDiameter
import IndependentPrice
import TightShore
import ThresholdGap

/-!
# Neighbor sets for a common parity

At a first failure, the neighbor count of some set of negative radii
is at most the size of that set.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A residual below three on the projection and above two on all subtour
points has a connected graph of zero edges. -/
theorem zero_connected_lt_three
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) (f : V → V → ℕ)
    (hfs : ∀ i j, f i j = f j i)
    (hcost : objective (fun i j => (f i j : ℝ)) (used U) < 3)
    (hlow : ∀ x, SubtourFeasible x →
      2 < objective (fun i j => (f i j : ℝ)) x) :
    ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ i ∈ S, ∃ j ∉ S, f i j = 0 := by
  intro S hSne hSproper
  by_contra hno
  push_neg at hno
  let g : V → V → ℕ := fun i j => f i j - across S i j
  have hgs (i j : V) : g i j = g j i := by
    simp only [g, across, hfs i j, ne_comm]
  have hdecomp (i j : V) : f i j = g i j + across S i j := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [g, across, hi, hj]
    · have hf : 0 < f i j := Nat.pos_of_ne_zero (hno i hi j hj)
      simp [g, across, hi, hj]
      omega
    · have hf : 0 < f i j := Nat.pos_of_ne_zero fun hz =>
        hno j hj i hi (hfs j i ▸ hz)
      simp [g, across, hi, hj]
      omega
    · simp [g, across, hi, hj]
  have hobj (x : V → V → ℝ) (hx : SubtourFeasible x) :
      objective (fun i j => (f i j : ℝ)) x =
        objective (fun i j => (g i j : ℝ)) x + cutWeight x S := by
    rw [show (fun i j => (f i j : ℝ)) =
        fun i j => (g i j : ℝ) + delta S i j by
      funext i j
      rw [hdecomp]
      simp [cast_across]]
    rw [objective_add, objective_delta hx.symm]
  have hbudget : cutWeight (used U) S +
      2 * objective (fun i j => (g i j : ℝ)) (used U) < 4 := by
    linarith [hu.feasible.subtour S hSne hSproper, hobj (used U) hu.feasible]
  obtain ⟨x, hx, hcut, hz, -⟩ :=
    TripleWeights.tight_shore hu hn g hgs S hSne hSproper hbudget
  linarith [hlow x hx, hobj x hx]

/-- At a first failure, a common parity with deficit three gives a nonempty set
of negative radii. The set has at most six members unless it and its neighbors cover the graph. -/
theorem common_price_neighbors
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (hprev : Denominator (k - 1) (used U))
    (L : Multiset (Finset V)) (q p : V → ℕ)
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hshort : k * (∑ i, p i) < k + ∑ i, q i)
    (hp : ∀ i j, Even (p i + p j))
    (hprice : ∀ i j, p i + p j ≤ 2 * armPrice k q (lengthSum L) i j)
    (hsum : (∑ i, p i) + 3 = (L.card + ∑ i, q i) ⌈/⌉ k)
    (hbad : objective (fun i j =>
      (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ)) :
    ∃ I N : Finset V, I.Nonempty ∧ (∀ i ∈ I, k * p i < q i) ∧
      (∀ j ∈ N, q j ≤ k * p j) ∧ N.card ≤ I.card ∧
      (I ∪ N ≠ univ → I.card ≤ 6) ∧ (I ∪ N = univ → Fintype.card V ≤ 16) ∧
      ∀ i ∈ I, ∀ j, i ≠ j →
        2 * armPrice k q (lengthSum L) i j = p i + p j → j ∈ N := by
  let C := armPrice k q (lengthSum L)
  let f : V → V → ℕ := fun i j => C i j - (p i + p j) / 2
  let b : V → ℕ := fun i => k * p i
  have hk0 : 0 < k := by omega
  have hcard : k * ((∑ i, p i) + 2) < L.card + ∑ i, q i := by
    by_contra! h
    have := (ceilDiv_le_iff_le_mul hk0).mpr h
    omega
  have hpar (i j : V) : p i % 2 = p j % 2 := by
    have := Nat.even_iff.mp (hp i j)
    omega
  have hfs (i j : V) : f i j = f j i := by
    simp only [f, C, arm_symmetric k L q i j, add_comm (p i)]
  have hvalue (x : V → V → ℝ) (hx : SubtourFeasible x) :
      objective (fun i j => (C i j : ℝ)) x =
        objective (fun i j => (f i j : ℝ)) x + ∑ i, (p i : ℝ) :=
    SubtourFeasible.even_price_value hx C p hpar hprice
  have hfcost : objective (fun i j => (f i j : ℝ)) (used U) < 3 := by
    rw [← hsum] at hbad
    push_cast at hbad
    linarith [hvalue (used U) hu.feasible]
  have hflow : ∀ x, SubtourFeasible x →
      2 < objective (fun i j => (f i j : ℝ)) x := by
    intro x hx
    have h1 : (k : ℝ) * ((∑ i, (p i : ℝ)) + 2) <
        ((L.card + ∑ i, q i : ℕ) : ℝ) := by exact_mod_cast hcard
    have h2 := h1.trans_le (arm_floor hx hk0 L q hL he)
    rw [show armPrice k q (lengthSum L) = C from rfl, hvalue x hx] at h2
    have := lt_of_mul_lt_mul_left h2 (Nat.cast_nonneg k)
    linarith
  have hconn := zero_connected_lt_three hu hn f hfs hfcost hflow
  have htight (i j : V) (hz : f i j = 0) : 2 * C i j = p i + p j := by
    have h : p i + p j ≤ 2 * C i j := hprice i j
    dsimp only [f] at hz
    omega
  have hz (i j : V) (h : f i j = 0) :
      lengthSum L i j + q i + q j ≤ b i + b j := by
    have ht := arm_total hk0 q (lengthSum L) i j (he i j)
    change _ = 2 * k * C i j at ht
    rw [mul_comm 2, mul_assoc, htight i j h, mul_add] at ht
    unfold b
    omega
  by_contra hno
  let P := univ.filter fun v => b v < q v
  have hactive (A : Finset V)
      (hh : ∀ i ∈ A ∩ P, ∀ j, i ≠ j → f i j = 0 → j ∈ A ∧ j ∉ P) :
      2 * (A ∩ P).card + (if A.Nonempty then 1 else 0) ≤
        A.card + (A ∩ ∅).card := by
    simp only [inter_empty, card_empty, add_zero]
    by_cases hi : (A ∩ P).Nonempty
    · have hlt : (A ∩ P).card < (A \ P).card := by
        by_contra! h
        have hdis : Disjoint (A ∩ P) (A \ P) :=
          disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
        have hf (i) (hi : i ∈ A ∩ P) (j) (hij : i ≠ j) (he : f i j = 0) :
            j ∈ A \ P := mem_sdiff.mpr (hh i hi j hij he)
        apply hno
        refine ⟨A ∩ P, A \ P, hi, ?_, ?_, h,
          hu.independent_card_le_six f hfs _ _ hdis hf hfcost h,
          hu.card_le_sixteen_of_independent_cover f hfs _ _ hdis hf hfcost h, ?_⟩
        · exact fun i h => (mem_filter.mp (mem_inter.mp h).2).2
        · intro j hj
          exact le_of_not_gt fun ht =>
            (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, ht⟩)
        · intro i hi j hij heq
          change 2 * C i j = _ at heq
          exact hf i hi j hij (by unfold f; omega)
      have := card_inter_add_card_sdiff A P
      split <;> omega
    · rw [not_nonempty_iff_eq_empty.mp hi, card_empty, mul_zero, zero_add]
      split
      · exact card_pos.mpr (by assumption)
      exact Nat.zero_le _
  have hbound (i j : V) : lengthSum L i j + q i + q j ≤
      k * (p i + p j) + 2 * (k - 1) * f i j := by
    rw [Nat.mul_add]
    by_cases hf : f i j = 0
    · simpa [b, hf] using hz i j hf
    have hd := interval_diameter_of_counts L q b f hconn hz ∅ hactive i j
    have hsum' : ∑ v, b v < k + ∑ v, q v := by
      unfold b
      rw [← mul_sum]
      exact hshort
    simp only [sum_empty, mul_zero, add_zero] at hd
    have hm := Nat.le_mul_of_pos_right (2 * (k - 1)) (Nat.pos_of_ne_zero hf)
    change _ ≤ b i + b j + _
    omega
  rw [Nat.mul_add] at hcard
  refine denominator_descent hu.feasible hn L hL (show 0 < k - 1 by omega)
    p q f he hp ?_ 2 ?_ (by norm_num; exact hfcost) hprev
  · simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using hbound
  · rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
    omega

#print axioms zero_connected_lt_three
#print axioms common_price_neighbors

end

end HalfCuts
