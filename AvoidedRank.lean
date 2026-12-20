import PartitionCharge
import JointFee
import PathSubtour

/-!
# Partition bound from avoided cuts

A vertex charge for each color can cover cuts with no edges of that color.
Each edge has one color. Thus the sum for all colors gives a partition bound.
-/

namespace RailBridge

open Finset

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype D] [Nonempty D] {g : E → V × V} {T : D → Finset E}

/-- A different charge for each color can cover narrow cuts without this color. -/
theorem partition_of_avoided_cuts {k : ℕ} (hk : 0 < k)
    (hu : ∀ e, ∃! d, e ∈ T d)
    (a : D → V → ℕ) (ha : ∀ d, ∑ v, a d v ≤ k)
    (hcut : ∀ d (f : V → Bool), PathSubtour.Nonconstant f →
      (∀ e ∈ T d, f (g e).1 = f (g e).2) →
      k ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card +
        ∑ v ∈ univ.filter (fun v => f v = true), a d v) :
    PartitionBounds (fun _ : Unit × D => g) (fun i => T i.2)
      (fun _ => 1) (fun _ => 2 * ((Fintype.card D : ℝ) - 1) / k) := by
  intro P φ hφ
  have hcol (d : D) :
      k * ((univ.image (φ ((), d))).card - 1) ≤ 2 * (P \ T d).card := by
    by_cases hcard : (univ.image (φ ((), d))).card ≤ 1
    · simp [Nat.sub_eq_zero_of_le hcard]
    have hpart := partition_edges g (φ ((), d)) k (a d) (by
      intro j hj hother
      obtain ⟨v, _, hv⟩ := mem_image.mp hj
      let f : V → Bool := fun u => decide (φ ((), d) u = j)
      have hn : PathSubtour.Nonconstant f := by
        obtain ⟨u, hu'⟩ := hother
        refine ⟨u, v, ?_⟩
        simp [f, hv, hu']
      have hTd : ∀ e ∈ T d, f (g e).1 = f (g e).2 := fun e he =>
        congrArg (fun q => decide (q = j)) (hφ ((), d) e (Or.inl he))
      simpa only [f, decide_eq_true_eq] using hcut d f hn hTd) (lt_of_not_ge hcard)
    have hcross :
        (univ.filter fun e => φ ((), d) (g e).1 ≠ φ ((), d) (g e).2).card ≤
          (P \ T d).card := by
      apply card_le_card
      intro e he
      have hne := (mem_filter.mp he).2
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · by_contra hnP
        exact hne (hφ ((), d) e (Or.inr hnP))
      · intro heT
        exact hne (hφ ((), d) e (Or.inl heT))
    have hdecomp : k * (univ.image (φ ((), d))).card =
        k * ((univ.image (φ ((), d))).card - 1) + k := by
      have h1 : 1 ≤ (univ.image (φ ((), d))).card := by omega
      calc
        k * (univ.image (φ ((), d))).card
            = k * ((univ.image (φ ((), d))).card - 1 + 1) := by rw [Nat.sub_add_cancel h1]
        _ = k * ((univ.image (φ ((), d))).card - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
    have hbudget := ha d
    omega
  have hunique (e : E) :
      (∑ d : D, if e ∉ T d then (1 : ℕ) else 0) = Fintype.card D - 1 := by
    letI : DecidableEq D := Classical.decEq D
    obtain ⟨d₀, hd₀, huniq⟩ := hu e
    have hfilt : (univ.filter fun d : D => e ∉ T d) = univ.erase d₀ := by
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun hne hd => hne (hd ▸ hd₀), fun hne hmem => hne (huniq d hmem)⟩
    rw [← sum_filter, hfilt, sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ d₀), card_univ]
  have hsum_nat :
      k * ∑ d : D, ((univ.image (φ ((), d))).card - 1) ≤
        2 * (P.card * (Fintype.card D - 1)) := by
    calc
      k * ∑ d : D, ((univ.image (φ ((), d))).card - 1)
          = ∑ d : D, k * ((univ.image (φ ((), d))).card - 1) := by rw [mul_sum]
      _ ≤ ∑ d : D, 2 * (P \ T d).card := sum_le_sum fun d _ => hcol d
      _ = 2 * ∑ d : D, (P \ T d).card := by rw [← mul_sum]
      _ = 2 * (P.card * (Fintype.card D - 1)) := by
          congr 1
          calc
            ∑ d : D, (P \ T d).card
                = ∑ d : D, ∑ e ∈ P, if e ∉ T d then 1 else 0 := by
                  refine sum_congr rfl fun d _ => ?_
                  have hsdiff : P \ T d = P.filter (fun e => e ∉ T d) := by
                    ext e
                    simp
                  rw [← sum_filter, ← hsdiff, sum_const, smul_eq_mul, mul_one]
            _ = ∑ e ∈ P, ∑ d : D, if e ∉ T d then 1 else 0 := sum_comm
            _ = ∑ _e ∈ P, (Fintype.card D - 1) := sum_congr rfl fun e _ => hunique e
            _ = P.card * (Fintype.card D - 1) := by rw [sum_const, smul_eq_mul]
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hDpos : 1 ≤ Fintype.card D := Fintype.card_pos
  have hsum_real :
      (k : ℝ) * ∑ d : D, (((univ.image (φ ((), d))).card - 1 : ℕ) : ℝ) ≤
        2 * ((P.card : ℝ) * ((Fintype.card D : ℝ) - 1)) := by
    have hcast :
        ((k * ∑ d : D, ((univ.image (φ ((), d))).card - 1) : ℕ) : ℝ) ≤
          ((2 * (P.card * (Fintype.card D - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    simpa [Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hDpos] using hcast
  have hlhs :
      (∑ i : Unit × D, (1 : ℝ) * (((univ.image (φ i)).card - 1 : ℕ) : ℝ)) =
        ∑ d : D, (((univ.image (φ ((), d))).card - 1 : ℕ) : ℝ) := by
    simp [Fintype.sum_prod_type]
  have hrhs :
      (∑ _e ∈ P, (2 * ((Fintype.card D : ℝ) - 1) / (k : ℝ))) =
        (2 * ((P.card : ℝ) * ((Fintype.card D : ℝ) - 1))) / (k : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [hlhs, hrhs, le_div_iff₀' hkR]
  exact hsum_real

#print axioms partition_of_avoided_cuts

end RailBridge
