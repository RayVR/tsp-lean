import RankRounding

/-!
# Integral subsets from half-integral charges

A half-integral charge vector on `E` does not always have an integer sum.
To make the total sum an integer, this file uses two copies on `Bool × E`.
The rank of a subset of `Bool × E` is the sum of the ranks of its two copies.
Then `rank_round` with one group gives a subset of `Bool × E`.
Each copy obeys the rank lower bound.
The copy with the lower cost obeys the cost bound.
-/

namespace RailBridge
open Finset

private def copySlice {E : Type} [Fintype E] [DecidableEq E]
    (i : Bool) (X : Finset (Bool × E)) : Finset E :=
  univ.filter fun e => (i, e) ∈ X

private lemma copySlice_union {E : Type} [Fintype E] [DecidableEq E]
    (i : Bool) (X Y : Finset (Bool × E)) :
    copySlice i (X ∪ Y) = copySlice i X ∪ copySlice i Y := by
  ext e
  simp [copySlice]

private lemma copySlice_inter {E : Type} [Fintype E] [DecidableEq E]
    (i : Bool) (X Y : Finset (Bool × E)) :
    copySlice i (X ∩ Y) = copySlice i X ∩ copySlice i Y := by
  ext e
  simp [copySlice]

private lemma sum_over_copies {E : Type} [Fintype E] [DecidableEq E]
    (X : Finset (Bool × E)) (f : Bool × E → ℝ) :
    ∑ p ∈ X, f p =
      (∑ e ∈ copySlice false X, f (false, e)) +
      (∑ e ∈ copySlice true X, f (true, e)) := by
  calc
    ∑ p ∈ X, f p = ∑ p : Bool × E, if p ∈ X then f p else 0 := by
      rw [sum_ite_mem, univ_inter]
    _ = ∑ i : Bool, ∑ e : E, if (i, e) ∈ X then f (i, e) else 0 :=
      Fintype.sum_prod_type _
    _ = (∑ e : E, if (true, e) ∈ X then f (true, e) else 0) +
        (∑ e : E, if (false, e) ∈ X then f (false, e) else 0) :=
      Fintype.sum_bool _
    _ = (∑ e ∈ copySlice false X, f (false, e)) +
        (∑ e ∈ copySlice true X, f (true, e)) := by
      rw [add_comm]
      simp [copySlice, sum_filter]

private def isolatedCopy {E : Type} [DecidableEq E] (i : Bool) (P : Finset E) :
    Finset (Bool × E) :=
  P.image (Prod.mk i)

private lemma copySlice_isolated_same {E : Type} [Fintype E] [DecidableEq E]
    (i : Bool) (P : Finset E) :
    copySlice i (isolatedCopy i P) = P := by
  ext e
  simp [copySlice, isolatedCopy]

private lemma copySlice_isolated_other {E : Type} [Fintype E] [DecidableEq E]
    {i j : Bool} (hij : j ≠ i) (P : Finset E) :
    copySlice j (isolatedCopy i P) = ∅ := by
  ext e
  simp [copySlice, isolatedCopy, hij.symm]

theorem round_half_charges {E : Type} [Fintype E] [DecidableEq E]
    (r : Finset E → ℕ) (hr : ∀ P Q, r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q))
    (a : E → ℕ) (ha : ∀ e, a e ≤ 2)
    (h : ∀ P, 2 * r P ≤ ∑ e ∈ P, a e)
    (w : E → ℝ) :
    ∃ U : Finset E, (∀ P, r P ≤ (P ∩ U).card) ∧
      2 * (∑ e ∈ U, w e) ≤ ∑ e, (a e : ℝ) * w e := by
  let s : Finset (Bool × E) → ℕ := fun X =>
    r (copySlice false X) + r (copySlice true X)
  let g : Bool × E → Unit := fun _ => ()
  let m : Unit → ℕ := fun _ => ∑ e, a e
  let x : Bool × E → ℝ := fun p => (a p.2 : ℝ) / 2
  let w' : Bool × E → ℝ := fun p => w p.2
  have hs : ∀ X Y, s X + s Y ≤ s (X ∪ Y) + s (X ∩ Y) := by
    intro X Y
    have h0 := hr (copySlice false X) (copySlice false Y)
    have h1 := hr (copySlice true X) (copySlice true Y)
    simp only [s, copySlice_union, copySlice_inter]
    omega
  have hx : x ∈ rankSection s g m := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      have hle : (a p.2 : ℝ) ≤ 2 := by exact_mod_cast ha p.2
      constructor <;> dsimp only [x] <;> linarith [Nat.cast_nonneg (α := ℝ) (a p.2)]
    · intro j
      have hfilt : univ.filter (fun p : Bool × E => g p = j) = univ := by
        ext p
        cases j
        simp [g]
      rw [hfilt]
      calc
        ∑ p : Bool × E, x p = ∑ _i : Bool, ∑ e : E, (a e : ℝ) / 2 :=
          Fintype.sum_prod_type _
        _ = (∑ e : E, (a e : ℝ) / 2) + (∑ e : E, (a e : ℝ) / 2) :=
          Fintype.sum_bool _
        _ = ∑ e : E, (a e : ℝ) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          ring
        _ = (m j : ℝ) := by simp [m]
    · intro X
      have hhalf : ∀ P : Finset E, (r P : ℝ) ≤ ∑ e ∈ P, (a e : ℝ) / 2 := by
        intro P
        have hP : 2 * (r P : ℝ) ≤ ∑ e ∈ P, (a e : ℝ) := by exact_mod_cast h P
        have h2 : 2 * ∑ e ∈ P, (a e : ℝ) / 2 = ∑ e ∈ P, (a e : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
        linarith
      rw [sum_over_copies]
      dsimp only [s, x]
      push_cast
      linarith [hhalf (copySlice false X), hhalf (copySlice true X)]
  obtain ⟨F, _, hF_rank, hF_cost⟩ := rank_round hs hx w'
  have hcopy_rank : ∀ i : Bool, ∀ P : Finset E, r P ≤ (P ∩ copySlice i F).card := by
    intro i P
    have hX := hF_rank (isolatedCopy i P)
    rw [sum_over_copies] at hX
    have hmem : ∀ e : E, (i, e) ∈ F ↔ e ∈ copySlice i F := by
      intro e
      simp [copySlice]
    have hsum :
        (∑ e ∈ copySlice false (isolatedCopy i P), if (false, e) ∈ F then (1 : ℝ) else 0) +
        (∑ e ∈ copySlice true (isolatedCopy i P), if (true, e) ∈ F then (1 : ℝ) else 0) =
        ((P ∩ copySlice i F).card : ℝ) := by
      cases i
      · rw [copySlice_isolated_same false P, copySlice_isolated_other Bool.false_ne_true.symm P]
        simp only [sum_empty, add_zero, hmem, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
      · rw [copySlice_isolated_same true P, copySlice_isolated_other Bool.false_ne_true P]
        simp only [sum_empty, zero_add, hmem, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    have hs_ge : (r P : ℝ) ≤ (s (isolatedCopy i P) : ℝ) := by
      cases i
      · simp [s, copySlice_isolated_same false P, copySlice_isolated_other Bool.false_ne_true.symm P]
      · simp [s, copySlice_isolated_same true P, copySlice_isolated_other Bool.false_ne_true P]
    exact_mod_cast hs_ge.trans (hX.trans_eq hsum)
  have hcost_sum :
      (∑ e ∈ copySlice false F, w e) + (∑ e ∈ copySlice true F, w e) ≤
      ∑ e, (a e : ℝ) * w e := by
    rw [sum_over_copies] at hF_cost
    have hrhs : ∑ p : Bool × E, x p * w' p = ∑ e, (a e : ℝ) * w e := by
      calc
        ∑ p : Bool × E, x p * w' p = ∑ _i : Bool, ∑ e : E, ((a e : ℝ) / 2) * w e :=
          Fintype.sum_prod_type _
        _ = (∑ e : E, ((a e : ℝ) / 2) * w e) + (∑ e : E, ((a e : ℝ) / 2) * w e) :=
          Fintype.sum_bool _
        _ = ∑ e : E, (a e : ℝ) * w e := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          ring
    exact hF_cost.trans_eq hrhs
  by_cases hle : ∑ e ∈ copySlice false F, w e ≤ ∑ e ∈ copySlice true F, w e
  · exact ⟨copySlice false F, hcopy_rank false, by linarith⟩
  · exact ⟨copySlice true F, hcopy_rank true, by linarith⟩

#print axioms round_half_charges

end RailBridge
