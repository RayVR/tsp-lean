import ConePenalty
import SignedSlacks

namespace SignedPenalty
open Finset FractionalCuts LiftedSubtour TourHull

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def gap (c : V → V → ℝ) (v : ℝ) :
    (Finset (V × V) → ℝ) →ₗ[ℝ] ℝ :=
  (1/2 : ℝ) • (∑ i, ∑ j, c i j • LinearMap.proj {(i,j)}) - v • LinearMap.proj ∅

private noncomputable def excess (F : Finset (Finset V)) :
    (Finset (V × V) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ A ∈ F, ((∑ i ∈ A, ∑ j ∈ Aᶜ, LinearMap.proj {(i,j)}) -
    (2 : ℝ) • LinearMap.proj ∅)

omit [DecidableEq V] in
private theorem gap_eq (c : V → V → ℝ) (v : ℝ) (m : Finset (V × V) → ℝ) :
    gap c v m = objective c (fun i j => m {(i,j)}) - v * m ∅ := by
  simp [gap,objective,LinearMap.sum_apply]

private theorem excess_eq (F : Finset (Finset V)) (m : Finset (V × V) → ℝ) :
    excess F m = ∑ A ∈ F, (cutWeight (fun i j => m {(i,j)}) A - 2 * m ∅) := by
  simp [excess,cutWeight,crossWeight,LinearMap.sum_apply]

private theorem excess_spec {d : ℕ} (F : Finset (Finset V))
    (hp : ∀ A ∈ F, A.Nonempty ∧ A ≠ univ)
    {m : Finset (V × V) → ℝ} (hm : Signed d m) :
    0 ≤ excess F m ∧ (excess F m = 0 → Tight F (fun i j => m {(i,j)})) := by
  rw [excess_eq,hm.normalized,mul_one]
  have h (A) (hA : A ∈ F) : 0 ≤ cutWeight (fun i j => m {(i,j)}) A - 2 :=
    sub_nonneg.mpr (hm.projection.subtour A (hp A hA).1 (hp A hA).2)
  exact ⟨sum_nonneg h,fun he A hA _ _ =>
    sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg h).mp he A hA)⟩

/-- A finite price for the cut equations gives a bound for the full signed relaxation.
Equality in the new bound forces all the cut equations. -/
theorem price (d : ℕ) (F : Finset (Finset V)) (c : V → V → ℝ) (v : ℝ)
    (hp : ∀ A ∈ F, A.Nonempty ∧ A ≠ univ)
    (hface : ∀ m : Finset (V × V) → ℝ, Signed d m → Tight F (fun i j => m {(i,j)}) →
      v ≤ objective c (fun i j => m {(i,j)})) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : ℝ, L ≤ P → ∀ m : Finset (V × V) → ℝ, Signed d m →
      let x := fun i j => m {(i,j)}
      v + 2 * P * F.card ≤ objective c x + P * (∑ A ∈ F, cutWeight x A) ∧
      (objective c x + P * (∑ A ∈ F, cutWeight x A) = v + 2 * P * F.card → Tight F x) := by
  obtain ⟨B,hB⟩ := tests_slacks (V := V) d
  have h : ∀ m, (∀ f ∈ B, 0 ≤ f m) → excess F m = 0 → 0 ≤ gap c v m := by
    intro m hb he
    have ht := (hB m).mp hb
    have h0 : feasible (m ∅) (fun i j => m {(i,j)}) := ht ∅ [] (by simp)
    rcases h0.nonneg_q.eq_or_lt with hzero | hpos
    · have hx (i j : V) : m {(i,j)} = 0 :=
        le_antisymm ((h0.le_q i j).trans hzero.ge) (h0.nonneg_x i j)
      simp [gap_eq,← hzero,objective,hx]
    · have hm := scale_tests ht hpos
      have he' : excess F ((m ∅)⁻¹ • m) = 0 := by rw [map_smul,he,smul_zero]
      have htight := (excess_spec F hp hm).2 he'
      have hh : 0 ≤ gap c v ((m ∅)⁻¹ • m) := by
        rw [gap_eq,hm.normalized,mul_one]
        exact sub_nonneg.mpr (hface _ hm htight)
      rw [map_smul,smul_eq_mul] at hh
      exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hpos)
  obtain ⟨L,hL,hle⟩ := ConePenalty.exact_price B (gap c v) (excess F) h
  refine ⟨L,hL,?_⟩
  intro P hP m hm x
  obtain ⟨hx,ht⟩ := excess_spec F hp hm
  obtain ⟨hl,he⟩ := hle P hP m ((hB m).mpr hm.tests) hx
  have hid : gap c v m + P * excess F m =
      objective c x + P * (∑ A ∈ F, cutWeight x A) - (v + 2 * P * F.card) := by
    rw [gap_eq,excess_eq,hm.normalized,sum_sub_distrib,sum_const,nsmul_eq_mul]
    dsimp [x]
    ring
  rw [hid] at hl he
  exact ⟨sub_nonneg.mp hl,fun heq => ht (he (sub_eq_zero.mpr heq))⟩

#print axioms price

end SignedPenalty
