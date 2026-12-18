import SupportClosure

/-!
# Descent from common-parity endpoint prices

A common-parity endpoint price converts a strict rounded-tree witness at
one denominator into a strict witness at the preceding denominator.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A common-parity endpoint bound gives a violation at the smaller denominator. -/
theorem denominator_descent {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hn : 3 ≤ Fintype.card V) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    {k' : ℕ} (hk' : 0 < k') (p q : V → ℕ) (f : V → V → ℕ)
    (hD : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hp : ∀ i j, Even (p i + p j))
    (hbound : ∀ i j, lengthSum L i j + q i + q j ≤
      (k' + 1) * (p i + p j) + 2 * k' * f i j)
    (hcard : (k' + 1) * (∑ i, p i) + k' < L.card + ∑ i, q i)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) x < 2) :
    ¬ Denominator k' x := by
  intro hden
  let q' : V → ℕ := fun i ↦ q i + (k' - 1) * p i
  obtain ⟨K, hK, hlength, hKcard⟩ := add_singletons hn L hL q'
  have heven (i j : V) : Even (lengthSum K i j) := by
    by_cases hij : i = j
    · subst j
      simp [lengthSum, across]
    rw [hlength i j hij]
    have he := (hD i j).add ((hp i j).mul_left (k' - 1))
    convert he using 1
    simp only [q', mul_add]
    ring
  have hlower : ((K.card ⌈/⌉ k' : ℕ) : ℝ) ≤ objective (treePrice K k') x :=
    tree_of_round hx hn hk' hden K hK heven
  have hcoef : (k' + 1) + (k' - 1) = 2 * k' := by omega
  have hprice (i j : V) :
      treePrice K k' i j ≤
        ((f i j + p i + p j : ℕ) : ℝ) := by
    by_cases hij : i = j
    · subst j
      simp [treePrice, halfDist, lengthSum, across]
      positivity
    have hlen := hlength i j hij
    have hraw := hbound i j
    have htarget : lengthSum K i j ≤
        2 * k' * (f i j + p i + p j) := by
      rw [hlen]
      dsimp [q']
      calc
        lengthSum L i j + (q i + (k' - 1) * p i) +
            (q j + (k' - 1) * p j) =
            (lengthSum L i j + q i + q j) +
              (k' - 1) * (p i + p j) := by ring
        _ ≤ ((k' + 1) * (p i + p j) + 2 * k' * f i j) +
              (k' - 1) * (p i + p j) :=
            Nat.add_le_add_right hraw _
        _ = 2 * k' * (f i j + p i + p j) := by
          calc
            ((k' + 1) * (p i + p j) + 2 * k' * f i j) +
                (k' - 1) * (p i + p j) =
                2 * k' * f i j +
                  ((k' + 1) + (k' - 1)) * (p i + p j) := by ring
            _ = 2 * k' * f i j + 2 * k' * (p i + p j) := by rw [hcoef]
            _ = 2 * k' * (f i j + p i + p j) := by ring
    have hhalf : halfDist K i j ≤
        k' * (f i j + p i + p j) := by
      have heq : lengthSum K i j = 2 * halfDist K i j := by
        unfold halfDist
        have := Nat.even_iff.mp (heven i j)
        omega
      rw [heq] at htarget
      apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
      simpa only [mul_assoc] using htarget
    unfold treePrice
    norm_cast
    rw [ceilDiv_le_iff_le_mul hk']
    simpa [mul_comm] using hhalf
  have hupper : objective (treePrice K k') x ≤
      objective (fun i j ↦ ((f i j + p i + p j : ℕ) : ℝ)) x :=
    objective_mono hx hprice
  have htarget_value :
      objective (fun i j ↦ ((f i j + p i + p j : ℕ) : ℝ)) x =
        objective (fun i j ↦ (f i j : ℝ)) x + 2 * ∑ i, (p i : ℝ) := by
    rw [show (fun i j ↦ ((f i j + p i + p j : ℕ) : ℝ)) =
        fun i j ↦ (f i j : ℝ) + ((p i + p j : ℕ) : ℝ) by
      funext i j
      push_cast
      ring]
    rw [objective_add, objective_ends hx p]
  have hstrict : objective (treePrice K k') x < 2 + 2 * ∑ i, (p i : ℝ) := by
    rw [htarget_value] at hupper
    linarith
  have hq'sum : ∑ i, q' i = (∑ i, q i) + (k' - 1) * ∑ i, p i := by
    dsimp [q']
    rw [sum_add_distrib, mul_sum]
  have hthreshold : k' * (2 * (∑ i, p i) + 1) < K.card := by
    rw [hKcard, hq'sum]
    calc
      k' * (2 * (∑ i, p i) + 1) =
          ((k' + 1) * (∑ i, p i) + k') +
            (k' - 1) * (∑ i, p i) := by
        calc
          k' * (2 * (∑ i, p i) + 1) =
              k' + 2 * k' * (∑ i, p i) := by ring
          _ = k' + ((k' + 1) + (k' - 1)) * (∑ i, p i) := by rw [hcoef]
          _ = _ := by ring
      _ < (L.card + ∑ i, q i) + (k' - 1) * ∑ i, p i :=
        Nat.add_lt_add_right hcard _
      _ = L.card + ((∑ i, q i) + (k' - 1) * ∑ i, p i) := by ring
  have hceil : 2 * (∑ i, p i) + 2 ≤ K.card ⌈/⌉ k' := by
    have hcover : K.card ≤ k' * (K.card ⌈/⌉ k') :=
      (ceilDiv_le_iff_le_mul hk').mp le_rfl
    have hlt : 2 * (∑ i, p i) + 1 < K.card ⌈/⌉ k' :=
      Nat.lt_of_mul_lt_mul_left (hthreshold.trans_le hcover)
    omega
  have hcast : (2 : ℝ) + 2 * ∑ i, (p i : ℝ) ≤
      ((K.card ⌈/⌉ k' : ℕ) : ℝ) := by
    have hc : (((2 * (∑ i, p i) + 2 : ℕ) : ℝ)) ≤
        ((K.card ⌈/⌉ k' : ℕ) : ℝ) := by exact_mod_cast hceil
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
      add_comm] using hc
  linarith

#print axioms denominator_descent

end

end HalfCuts
