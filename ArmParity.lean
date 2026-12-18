import ArmDual
import ParityResidue

/-!
# Parity correction for cut trees at each denominator

A cut tree specifies lengths of internal edges and lengths of leaves.
Copies of vertices change the parities of the cuts.
The charge for a copy is the distance of the leaf length to a multiple
of the denominator. Two copies have no charge.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives OddMatching
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

private theorem nearest_price {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∃ r : ℕ, |(a : ℝ) / k - r| = (residue k a : ℝ) / k := by
  have hp : (0 : ℝ) < k := by positivity
  have ha : (a : ℝ) = (a % k : ℕ) + (k : ℝ) * (a / k : ℕ) := by
    exact_mod_cast (Nat.mod_add_div a k).symm
  rcases le_total (a % k) (k - a % k) with h | h
  · refine ⟨a / k, ?_⟩
    rw [residue,min_eq_left h,abs_of_nonneg]
    · field_simp
      linarith
    rw [sub_nonneg,le_div_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) (a % k)]
  refine ⟨a / k + 1, ?_⟩
  have hm := Nat.mod_lt a hk
  rw [residue,min_eq_right h, Nat.cast_sub hm.le, Nat.cast_add, Nat.cast_one,abs_of_nonpos]
  · field_simp
    linarith
  rw [sub_nonpos, div_le_iff₀ hp]
  linarith [Nat.cast_lt (α := ℝ) |>.mpr hm]

theorem ceiling_budget {k a b : ℕ} (hk : 0 < k)
    (h : k * (a ⌈/⌉ k) + b < a + k) :
    ((a ⌈/⌉ k : ℕ) : ℝ) ≤ (⌈(a : ℝ) / k - (b : ℝ) / k⌉ : ℝ) := by
  have hp : (0 : ℝ) < k := by positivity
  have h' : (k : ℝ) * (a ⌈/⌉ k : ℕ) + b < (a : ℝ) + k := by
    exact_mod_cast h
  suffices (↑(a ⌈/⌉ k : ℕ) : ℤ) ≤ ⌈(a : ℝ) / k - (b : ℝ) / k⌉ by
    exact_mod_cast this
  rw [← Int.sub_one_lt_iff,Int.lt_ceil,Int.cast_sub,Int.cast_one,Int.cast_natCast,
    ← sub_div,lt_div_iff₀ hp]
  linarith

theorem arms_parity (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ a b, Even (lengthSum L a b + q a + q b))
    (D : Finset V) (hn : Even (Fintype.card V + D.card))
    (ho : ∀ S ∈ L, Odd (S.card + (D ∩ S).card))
    (B : Finset V) (hb : B ⊆ D) (hd : D.card ≤ B.card + 2)
    (hr : k * ((L.card + ∑ a, q a) ⌈/⌉ k) + (∑ a ∈ B, residue k (q a)) <
      (L.card + ∑ a, q a) + k) :
    (((L.card + ∑ a, q a) ⌈/⌉ k : ℕ) : ℝ) ≤
      objective (fun a b => (armPrice k q (lengthSum L) a b : ℝ)) x := by
  choose r hnear using fun a => nearest_price hk (q a)
  have h := round_copies hx (armCost k q L) (armCost_symm k q L) (armCost_diag k q L)
    (armPotential k q) (fun S : ↥L.toFinset => (S : Finset V)) (armSplitWeight k L)
    (by intro i; unfold armSplitWeight; positivity)
    (fun _ _ h => arm_dual_bound hk q L he h) D hn
    (fun S => ho S (Multiset.mem_toFinset.mp S.property)) B hb hd r
  have heq : (∑ a ∈ B, |2 * armPotential k q a - r a|) =
      ((∑ a ∈ B, residue k (q a) : ℕ) : ℝ) / k := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [armPotential,← hnear]
    have hk' : (k : ℝ) ≠ 0 := by positivity
    congr 2
    field_simp
    ring
  rw [heq,arm_dual_value hk, armCost_value hx] at h
  exact (ceiling_budget hk hr).trans h

#print axioms arms_parity
end
end HalfCuts
