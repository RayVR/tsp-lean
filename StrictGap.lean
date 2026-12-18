import TerminalChargeBound
import ThresholdGap
import ThreeGap

/-!
# Strict gap bounds for all denominators

If the gap is three, the threshold inequality leaves only four and five.
For five, the remaining budget forces three neutral terminal shores.
Their combined charge contradicts the four-period test.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- When the error and spare total less than two, each terminal shore is neutral. -/
theorem neutral_charge (hu : TripleWeights U) {k : ℕ} (hk : 2 ≤ k)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hd : ∀ i j, lengthSum L i j < L.card) (hsize : 3 ≤ L.card)
    (hsmall : weigh U (triError k q (lengthSum L)) + totalSpare U L < 2) :
    3 * ((univ.filter fun i => ¬ k ∣ q i).card : ℝ) + 6 * k ≤
      4 * (L.card : ℝ) + ((k : ℝ) + 1) *
        (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  obtain ⟨A,B,C,P,ha,hb,hc,hab,hac,hbc,hp,ht,_,hs,hD⟩ :=
    terminal_splits r L hm hl hd hsize
  have hD' (i j : V) : lengthSum L i j =
      across B i j + across C i j + across A i j + lengthSum P i j := by rw [hD]; omega
  have hD'' (i j : V) : lengthSum L i j =
      across C i j + across A i j + across B i j + lengthSum P i j := by rw [hD]; omega
  have hA := end_region hab hac (fun S h => (ht S h).1) hD
  have hB := end_region hbc hab.symm (fun S h => (ht S h).2.1) hD'
  have hC := end_region hac.symm hbc.symm (fun S h => (ht S h).2.2) hD''
  have htot := (terminal_sends hu ha hb hc hp hs hD).1
  have hz := charged_tip hu (by omega : 0 < k) q (lengthSum L) (length_symm L) he
  refine three_terminal_charge hu hk q L he ha hb hc hab hac hbc hp hs hD ?_ ?_ ?_
  · by_contra h
    linarith [hz A ha hA h, spare_nonneg hu hb, spare_nonneg hu hc]
  · by_contra h
    linarith [hz B hb hB h, spare_nonneg hu ha, spare_nonneg hu hc]
  · by_contra h
    linarith [hz C hc hC h, spare_nonneg hu ha, spare_nonneg hu hb]

/-- Each gap for a violation exceeds half the denominator and is four units or more. -/
theorem strict_gap (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 0 < k) (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hf : objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used U) <
        (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    let N := L.card + ∑ v, q v
    let g := k * (N ⌈/⌉ k) - N
    4 ≤ g ∧ k < 2 * g ∧ 2 * k ≤ L.card + g ∧ L.card < 3 * g ∧ g < k := by
  intro N g
  have hp (S : Finset V) (hS : S ∈ L) := (hm S hS).1.proper
  have hbound : 3 ≤ g ∧ g < k ∧ L.card < 3*g := violation_gap hu hk r L q hm hl he hf
  have htwo : 2*k ≤ L.card + g := two_periods hu hn hk L q hp he hf
  refine ⟨?_, by omega, htwo, hbound.2.2, hbound.2.1⟩
  by_contra! hlt
  have hg : g = 3 := by omega
  have hk5 : k = 5 := by
    by_contra hv
    have hev : Even k := by rw [Nat.even_iff]; omega
    have h4 : 4 ≤ g := even_violation_gap hu hn hk hev r L q hm hl he hf
    omega
  subst k
  have hb := triangle_budget hu hk q L he hf
  change _ + _ + (L.card : ℝ) < 3 * (g : ℝ) at hb
  rw [hg] at hb
  norm_num at hb
  have hm7 : (7:ℝ) ≤ L.card := by exact_mod_cast (show 7 ≤ L.card by omega)
  obtain ⟨_, hd, _⟩ := branch_obstruction hu.feasible hk r L q
    (fun S hS => ⟨(hp S hS).1, (hm S hS).2⟩) hl he hf
  change ∀ a b, lengthSum L a b + 5 ≤ L.card + g at hd
  have hpay := neutral_charge hu (by decide : 2 ≤ 5) r L q hm hl he
    (fun i j => by have := hd i j; omega) (by omega) (by linarith)
  let X := univ.filter fun i => ¬ 5 ∣ q i
  have hres : ∑ i, q i % 5 ≤ 4 * X.card := by
    calc
      _ ≤ ∑ i, if ¬ 5 ∣ q i then 4 else 0 := by
        apply sum_le_sum
        intro i _
        simp only [Nat.dvd_iff_mod_eq_zero]
        split <;> omega
      _ = 4 * X.card := by rw [← sum_filter]; simp [X, mul_comm]
  have hmany : 4 ≤ X.card := by
    by_contra hfew
    have hx3 : X.card ≤ 3 := Nat.le_of_lt_succ (lt_of_not_ge hfew)
    exact (not_le.mpr hf) (four_periods hu.feasible hn hk L q hp he (by omega))
  have h4 : (4:ℝ) ≤ X.card := by exact_mod_cast hmany
  change 3 * (X.card : ℝ) + _ ≤ _ at hpay
  norm_num at hpay
  linarith only [h4, hb, hpay, hm7]

#print axioms neutral_charge
#print axioms strict_gap
end
end HalfCuts
