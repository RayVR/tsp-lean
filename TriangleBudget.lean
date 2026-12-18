import TriangleMeasure

/-!
# The total error of the three edge prices

One bound applies to the sum of the price error and the cut slacks.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

def totalSpare (U : V → V → V → ℝ) (L : Multiset (Finset V)) : ℝ :=
  (L.map (spare U)).sum

theorem totalSpare_nonneg (hu : TripleWeights U) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, large S) : 0 ≤ totalSpare U L := by
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨S,hS,rfl⟩ := Multiset.mem_map.mp hz
  exact spare_nonneg hu (hL S hS)

theorem totalSpare_price (hu : TripleWeights U) (L : Multiset (Finset V)) :
    2 * (totalSpare U L + 4 * L.card) =
      3 * objective (fun a b => (lengthSum L a b : ℝ)) (used U) := by
  rw [split_value hu.feasible]
  unfold totalSpare
  induction L using Multiset.induction_on with
  | empty => simp
  | cons A L ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    linarith [spare_cut hu A]

omit [Fintype V] [DecidableEq V] in
theorem triError_nonneg (k : ℕ) (q : V → ℕ) (D : V → V → ℕ) (a b c : V) :
    0 ≤ triError k q D a b c := by unfold triError; positivity

omit [DecidableEq V] in
theorem error_nonneg (hu : TripleWeights U) (k : ℕ) (q : V → ℕ) (D : V → V → ℕ) :
    0 ≤ weigh U (triError k q D) := by
  rw [← map_zero (weigh U)]
  exact weigh_le hu (triError_nonneg k q D)

theorem triangle_budget (hu : TripleWeights U) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V)) (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (hbad : objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) (used U) <
      (((L.card + ∑ v, q v) ⌈/⌉ k : ℕ) : ℝ)) :
    weigh U (triError k q (lengthSum L)) + totalSpare U L + L.card <
      3 * ((k * ((L.card + ∑ v, q v) ⌈/⌉ k) - (L.card + ∑ v, q v) : ℕ) : ℝ) := by
  let D := lengthSum L
  let r := fun a b => (armError k q D a b : ℝ)
  have h2 : (2:ℝ) • triError k q D = fun a b c => r a b + r a c + r b c := by
    funext a b c
    simp only [Pi.smul_apply,smul_eq_mul,triError,r]
    ring
  have htotal := arm_payment hu.feasible hk q D he
  simp only [Nat.cast_add] at htotal
  rw [objective_add (used U) r (fun a b => (D a b : ℝ))] at htotal
  have ht := weigh_perimeter hu r
  rw [← h2,map_smul,smul_eq_mul] at ht
  have hp : L.card + (∑ v, q v) ≤ k * ((L.card + ∑ v, q v) ⌈/⌉ k) :=
    (ceilDiv_le_iff_le_mul hk).mp le_rfl
  rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_add,Nat.cast_sum]
  have hs := totalSpare_price hu L
  have hh := mul_lt_mul_of_pos_left hbad (Nat.cast_pos (α := ℝ) |>.mpr hk)
  dsimp only [D] at ht htotal
  linarith only [ht,htotal,hs,hh]

#print axioms triangle_budget
end
end HalfCuts
