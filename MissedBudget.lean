import MissedParts
import MissedRank

/-!
# Partition bounds from missed parts

The proof makes one common refinement of all vertex maps. It then uses the sum bound on missed
parts and the rank bound for each state.
-/

namespace RailBridge

open Finset

variable {R V E : Type} [Fintype R] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]

/-- Cut bounds on missed parts give `PartitionBounds` for a common edge map. -/
theorem partition_of_misses (g : E → V × V) (U : R → Finset V) (p : R → ℝ)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (d : V → ℝ) (hd : (∑ v, d v) ≤ ∑ s, if U s = ∅ then p s else 0)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      (∑ s, if Disjoint A (U s) then p s else 0) ≤
        (∑ e, if (g e).1 ∈ A ↔ (g e).2 ∈ A then 0 else b e) / 2 + ∑ i ∈ A, d i)
    (T : R → Finset E) (hp : ∀ s, 0 ≤ p s)
    (hcluster : ∀ s, ∀ f : V → V, (∀ e ∈ T s, f (g e).1 = f (g e).2) →
      ∀ i ∈ U s, ∀ j ∈ U s, f i = f j) :
    PartitionBounds (fun _ => g) T p b := by
  classical
  intro P h hh
  let q : V → R → V := fun v s => h s v
  let f : V → V := fun v => Function.invFun q (q v)
  have hcoarse (s : R) (i j : V) (hfij : f i = f j) : h s i = h s j := by
    have hq : q i = q j := by
      calc
        q i = q (f i) := (Function.apply_invFun_apply (f := q) (a := i)).symm
        _ = q (f j) := congrArg q hfij
        _ = q j := Function.apply_invFun_apply (f := q) (a := j)
    exact congrFun hq s
  have hf (e : E) (he : e ∉ P) : f (g e).1 = f (g e).2 := by
    have hq : q (g e).1 = q (g e).2 := by
      funext s
      exact hh s e (Or.inr he)
    exact congrArg (Function.invFun q) hq
  by_cases hsmall : (univ.image f).card ≤ 1
  · have hzero (s : R) : (univ.image (h s)).card - 1 = 0 := by
      have hcard : (univ.image (h s)).card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro x hx y hy
        obtain ⟨i, -, rfl⟩ := mem_image.mp hx
        obtain ⟨j, -, rfl⟩ := mem_image.mp hy
        have hfij : f i = f j :=
          card_le_one.mp hsmall (f i) (mem_image_of_mem f (mem_univ i))
            (f j) (mem_image_of_mem f (mem_univ j))
        exact hcoarse s i j hfij
      exact Nat.sub_eq_zero_of_le hcard
    have hsum0 : (∑ s, p s * (((univ.image (h s)).card - 1 : ℕ) : ℝ)) = 0 :=
      sum_eq_zero fun s _ => by simp [hzero s]
    rw [hsum0]
    exact sum_nonneg fun e _ => hb e
  · have hsize : 1 < (univ.image f).card := lt_of_not_ge hsmall
    have hsum := sum_missed_parts g U p b hb d hd hcut P f hf hsize
    have hrank (s : R) :
        p s * (((univ.image (h s)).card - 1 : ℕ) : ℝ) + (if U s = ∅ then p s else 0) ≤
          ∑ j ∈ univ.image f, if Disjoint (univ.filter fun v => f v = j) (U s) then p s else 0 := by
      have hU : ∀ i ∈ U s, ∀ j ∈ U s, h s i = h s j :=
        hcluster s (h s) fun e he => hh s e (Or.inl he)
      have hr_nat := missed_parts_rank f (h s) (U s) (hcoarse s) hU
      have hr_real :
          (((univ.image (h s)).card - 1 : ℕ) : ℝ) + (if U s = ∅ then (1 : ℝ) else 0) ≤
            (((univ.image f).filter fun j =>
              Disjoint (univ.filter fun v => f v = j) (U s)).card : ℝ) := by
        have hcast :
            ((((univ.image (h s)).card - 1 + (if U s = ∅ then 1 else 0) : ℕ)) : ℝ) ≤
              (((univ.image f).filter fun j =>
                Disjoint (univ.filter fun v => f v = j) (U s)).card : ℝ) := by
          exact_mod_cast hr_nat
        simpa [Nat.cast_add, apply_ite Nat.cast] using hcast
      have hmul := mul_le_mul_of_nonneg_left hr_real (hp s)
      have hlhs :
          p s * ((((univ.image (h s)).card - 1 : ℕ) : ℝ) + (if U s = ∅ then (1 : ℝ) else 0)) =
            p s * (((univ.image (h s)).card - 1 : ℕ) : ℝ) + (if U s = ∅ then p s else 0) := by
        rw [mul_add, mul_ite, mul_one, mul_zero]
      have hrhs :
          p s * (((univ.image f).filter fun j =>
            Disjoint (univ.filter fun v => f v = j) (U s)).card : ℝ) =
            ∑ j ∈ univ.image f,
              if Disjoint (univ.filter fun v => f v = j) (U s) then p s else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      linarith
    have htot :
        (∑ s, p s * (((univ.image (h s)).card - 1 : ℕ) : ℝ)) +
          (∑ s, if U s = ∅ then p s else 0) ≤
          (∑ e ∈ P, b e) + ∑ s, if U s = ∅ then p s else 0 := by
      calc
        (∑ s, p s * (((univ.image (h s)).card - 1 : ℕ) : ℝ)) +
            (∑ s, if U s = ∅ then p s else 0)
            = ∑ s, (p s * (((univ.image (h s)).card - 1 : ℕ) : ℝ) +
                (if U s = ∅ then p s else 0)) := (sum_add_distrib).symm
        _ ≤ ∑ s, ∑ j ∈ univ.image f,
              if Disjoint (univ.filter fun v => f v = j) (U s) then p s else 0 :=
          sum_le_sum fun s _ => hrank s
        _ = ∑ j ∈ univ.image f, ∑ s,
              if Disjoint (univ.filter fun v => f v = j) (U s) then p s else 0 :=
          sum_comm
        _ ≤ (∑ e ∈ P, b e) + ∑ s, if U s = ∅ then p s else 0 := hsum
    exact le_of_add_le_add_right htot

#print axioms partition_of_misses

end RailBridge
