import TriangleMeasure
import TripleCovers

/-!
# Cut counts in a decomposition into permutations

The two internal triple masses give the total number of departures.
For a cut with two or more vertices on each side, this total is a minimum
of four times the denominator.
-/

namespace FractionalCuts
open Finset HalfCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tails of the arcs from a set to its complement in one permutation layer. -/
def departureSet (P : Equiv.Perm V) (S : Finset V) : Finset V :=
  S.filter fun i => P i ∉ S

/-- The number of arcs from a set to its complement in one permutation layer. -/
def departureCount (P : Equiv.Perm V) (S : Finset V) : ℕ :=
  (departureSet P S).card

private def outward (p : Equiv.Perm V) (S : Finset V) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, if p i = j then 1 else 0

private def inward (p : Equiv.Perm V) (S : Finset V) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, if p j = i then 1 else 0

private def internal (p : Equiv.Perm V) (S : Finset V) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if p i = j then 1 else 0

private theorem outward_eq_departures {I : Type} [Fintype I]
    (p : I → Equiv.Perm V) (S : Finset V) (s : I) :
    outward (p s) S = departureCount (p s) S := by
  unfold outward departureCount departureSet
  calc
    (∑ i ∈ S, ∑ j ∈ Sᶜ, if p s i = j then 1 else 0) =
        ∑ i ∈ S, if p s i ∉ S then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases h : p s i ∈ S <;> simp [h]
    _ = (S.filter fun i => p s i ∉ S).card := by
      exact Finset.sum_boole (α := ℕ) (fun i => p s i ∉ S) S

private theorem outward_add_internal (p : Equiv.Perm V) (S : Finset V) :
    outward p S + internal p S = S.card := by
  simp only [outward, internal, ← sum_add_distrib]
  rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro i hi
  rw [add_comm, sum_add_sum_compl]
  simp

private theorem inward_add_internal (p : Equiv.Perm V) (S : Finset V) :
    inward p S + internal p S = S.card := by
  have hint : internal p S = ∑ i ∈ S, ∑ j ∈ S, if p j = i then 1 else 0 := by
    unfold internal
    rw [sum_comm]
  rw [hint]
  simp only [inward]
  simp only [← sum_add_distrib]
  rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro i hi
  rw [add_comm, sum_add_sum_compl]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

private theorem inward_eq_outward (p : Equiv.Perm V) (S : Finset V) :
    inward p S = outward p S := by
  have ho := outward_add_internal p S
  have hi := inward_add_internal p S
  omega

private theorem layer_cut_eq {I : Type} [Fintype I]
    (p : I → Equiv.Perm V) (S : Finset V) (s : I) :
    (∑ i ∈ S, ∑ j ∈ Sᶜ,
      ((if p s i = j then 1 else 0) + (if p s j = i then 1 else 0))) =
      2 * departureCount (p s) S := by
  simp only [sum_add_distrib]
  change outward (p s) S + inward (p s) S = _
  rw [inward_eq_outward, outward_eq_departures]
  omega

private theorem layer_weight {m : V → V → V → ℕ} {q : ℕ}
    (hm : TripleCounts q m) (p : Fin (3 * q) → Equiv.Perm V)
    (hp : ∀ i j, (∑ s, ((if p s i = j then 1 else 0) + (if p s j = i then 1 else 0))) =
      ∑ l, m i j l) (S : Finset V) :
    ((∑ s, departureCount (p s) S : ℕ) : ℝ) =
      q * (spare (fun i j l => (m i j l : ℝ) / (3 * q)) S + 4) := by
  let U := fun i j l => (m i j l : ℝ) / (3 * q)
  have hu : TripleWeights U := hm.weights
  have hq : 0 < q := hm.positive
  have he (i j : V) : 3 * (q : ℝ) * used U i j =
      (((∑ s, ((if p s i = j then 1 else 0) +
        (if p s j = i then 1 else 0))) : ℕ) : ℝ) := by
    rw [hp]
    simp only [U,used, ← sum_div, ← Nat.cast_sum]
    field_simp
  have hnat :
      (∑ i ∈ S, ∑ j ∈ Sᶜ, ∑ s,
        ((if p s i = j then 1 else 0) + (if p s j = i then 1 else 0))) =
        2 * ∑ s, departureCount (p s) S := by
    rw [mul_sum]
    simp_rw [← layer_cut_eq p S]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hcut : 3 * (q : ℝ) * cutWeight (used U) S =
      2 * ((∑ s, departureCount (p s) S : ℕ) : ℝ) := by
    unfold cutWeight crossWeight
    simp only [mul_sum,he,← Nat.cast_sum]
    rw [hnat,Nat.cast_mul,Nat.cast_ofNat]
  change _ = _ * (spare U _ + 4)
  linarith [congrArg (fun x : ℝ => q * x) (spare_cut hu S)]

/-- The minimum total number of departures across a large cut. -/
theorem TripleCounts.layer_capacity {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (p : Fin (3 * q) → Equiv.Perm V)
    (hp : ∀ i j,
      (∑ s, ((if p s i = j then 1 else 0) +
        (if p s j = i then 1 else 0))) = ∑ l, m i j l)
    (S : Finset V) (hS : large S) :
    4 * q ≤ ∑ s, departureCount (p s) S := by
  have h := layer_weight hm p hp S
  have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (spare_nonneg hm.weights hS)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [h,Nat.cast_mul,Nat.cast_ofNat]
  linarith

private theorem zero_layer_excess (q : ℕ) (d : Fin (3 * q) → ℕ) (a : Fin (3 * q))
    (ha : d a = 0) (hcap : 4 * q ≤ ∑ s, d s) :
    q + 1 ≤ ∑ s ∈ univ.erase a, (d s - 1) ∧
      ∃ s, s ≠ a ∧ 2 ≤ d s := by
  classical
  have hq : 0 < q := by
    have := a.isLt
    omega
  have hsum : ∑ s ∈ univ.erase a, d s = ∑ s, d s := by
    rw [← sum_erase_add univ d (mem_univ a), ha, add_zero]
  have hle :
      (∑ s ∈ univ.erase a, d s) ≤
        (∑ s ∈ univ.erase a, (d s - 1)) + (univ.erase a).card := by
    calc
      (∑ s ∈ univ.erase a, d s) ≤
          ∑ s ∈ univ.erase a, ((d s - 1) + 1) := by
            apply sum_le_sum
            intro s hs
            omega
      _ = (∑ s ∈ univ.erase a, (d s - 1)) + (univ.erase a).card := by
            simp [sum_add_distrib]
  have hcard : (univ.erase a).card = 3 * q - 1 := by simp
  have hexcess : q + 1 ≤ ∑ s ∈ univ.erase a, (d s - 1) := by
    omega
  refine ⟨hexcess, ?_⟩
  by_contra h
  push_neg at h
  have hz : ∑ s ∈ univ.erase a, (d s - 1) = 0 := by
    apply sum_eq_zero
    intro s hs
    have hne := ne_of_mem_erase hs
    have := h s hne
    omega
  omega

theorem TripleCounts.layer_zero_capacity {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (p : Fin (3 * q) → Equiv.Perm V)
    (hp : ∀ i j,
      (∑ s, ((if p s i = j then 1 else 0) +
        (if p s j = i then 1 else 0))) = ∑ l, m i j l)
    (S : Finset V) (hS : large S) (a : Fin (3 * q))
    (ha : departureCount (p a) S = 0) :
    q + 1 ≤ ∑ s ∈ univ.erase a, (departureCount (p s) S - 1) ∧
      ∃ s, s ≠ a ∧ 2 ≤ departureCount (p s) S :=
  zero_layer_excess q (fun s => departureCount (p s) S) a ha (hm.layer_capacity p hp S hS)

/-- At a tight shore the total is at most six times the denominator.
It equals four times the denominator if and only if the complement is tight. -/
theorem TripleCounts.layer_tight {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (p : Fin (3 * q) → Equiv.Perm V)
    (hp : ∀ i j,
      (∑ s, ((if p s i = j then 1 else 0) +
        (if p s j = i then 1 else 0))) = ∑ l, m i j l)
    (S : Finset V)
    (ht : tripleMass (fun i j l => (m i j l : ℝ)/(3*q)) S = 2 * ((S.card : ℝ)-2)) :
    (∑ s, departureCount (p s) S) ≤ 6 * q ∧
    ((∑ s, departureCount (p s) S) = 4 * q ↔
      tripleMass (fun i j l => (m i j l : ℝ)/(3*q)) Sᶜ = 2 * ((Sᶜ.card : ℝ)-2)) := by
  let U := fun i j l => (m i j l : ℝ) / (3 * q)
  have hu : TripleWeights U := hm.weights
  have hh := hits_mass hu S
  have hc := hits_mass hu Sᶜ
  rw [compl_compl] at hc
  rw [weigh_contained_eq] at hh hc
  change tripleMass U _ = _ at ht
  have h := layer_weight hm p hp S
  change _ = (q:ℝ) * (spare U S + 4) at h
  have hq : (0:ℝ) < q := by exact_mod_cast hm.positive
  constructor
  · have hz : 0 ≤ weigh U (sends Sᶜ) := by
      rw [← map_zero (weigh U)]
      apply weigh_le hu
      intro i j l
      change (0:ℝ) ≤ _
      unfold sends
      split <;> norm_num
    have h6 : spare U S + 4 ≤ 6 := by unfold spare; linarith
    have hle := h.trans_le (mul_le_mul_of_nonneg_left h6 hq.le)
    rw [mul_comm (q:ℝ)] at hle
    exact_mod_cast hle
  have hr : (∑ s, departureCount (p s) S) = 4*q ↔ spare U S = 0 := by
    rw [← Nat.cast_inj (R := ℝ),h,Nat.cast_mul,Nat.cast_ofNat,mul_comm (4:ℝ)]
    rw [mul_right_inj' hq.ne']
    simp
  rw [hr]
  change _ ↔ tripleMass U Sᶜ = _
  unfold spare
  constructor <;> intro <;> linarith

#print axioms TripleCounts.layer_tight
#print axioms TripleCounts.layer_capacity
#print axioms TripleCounts.layer_zero_capacity

end
end FractionalCuts
