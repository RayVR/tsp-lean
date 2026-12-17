import GraphHierarchy

/-!
# Fractional prices on the support of a square witness

A uniform price bound on the support gives a bound on the full fractional objective.
If each support edge has unit cost, the two relaxations attain the degree lower bound.
-/

namespace GraphHierarchy
open Finset StandardSA

variable {V : Type} [Fintype V] [LinearOrder V] {r : ℕ} {y : Finset (Edge V) → ℝ}

theorem price_le (hr : 1 ≤ r) (hy : StandardSOS.Feasible r y)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) (M : ℝ)
    (he : ∀ e : Edge V, y {e} ≠ 0 → c e.1.1 e.1.2 ≤ M) :
    objective c (projection y) ≤ M * Fintype.card V := by
  obtain ⟨z,hz,hp⟩ := StandardSOS.exists_sa hr hy
  have hi (u v : V) : c u v * projection y u v ≤ M * projection y u v := by
    have h : 0 ≤ projection y u v := by
      rw [← hp,← SALifting.projection_orderedMoment]
      exact (SALifting.to_signed hz).projection.nonneg _ _
    by_cases h0 : projection y u v = 0
    · simp [h0]
    apply mul_le_mul_of_nonneg_right _ h
    rcases lt_trichotomy u v with huv|rfl|hvu
    · apply he ⟨(u,v),huv⟩
      rw [projection,value,dif_pos huv] at h0
      exact h0
    · simp [projection,value] at h0
    · rw [hc]
      apply he ⟨(v,u),hvu⟩
      rw [projection,value,dif_neg (not_lt.mpr hvu.le),dif_pos hvu] at h0
      exact h0
  have hd (u : V) : ∑ v, projection y u v = 2 := by
    rw [← hp]
    simpa only [projection,LiteralLifting.eval,hz.normalized,mul_one] using
      hz.degree ∅ [] (by simp) (by simp) (by simp) u
  unfold objective
  calc
    _ ≤ (1/2:ℝ) * ∑ u, ∑ v, M * projection y u v :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => hi u v) (by norm_num)
    _ = _ := by
      simp only [← mul_sum,hd,sum_const,card_univ,nsmul_eq_mul]
      ring

theorem exact_on_support (hr : 1 ≤ r) (hy : StandardSOS.Feasible r y)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i)
    (hl : ∀ i j, i ≠ j → 1 ≤ c i j)
    (he : ∀ e : Edge V, y {e} ≠ 0 → c e.1.1 e.1.2 = 1) :
    objective c (projection y) = Fintype.card V ∧
    IsLeast {b : ℝ | ∃ w, StandardSOS.Feasible r w ∧ objective c (projection w) = b}
      (Fintype.card V : ℝ) ∧
    IsLeast {b : ℝ | ∃ z, Feasible (r-1) z ∧ objective c (projection z) = b}
      (Fintype.card V : ℝ) := by
  obtain ⟨z,hz,hp⟩ := StandardSOS.exists_sa hr hy
  have hval : objective c (projection y) = Fintype.card V := by
    apply le_antisymm
    · simpa using price_le hr hy c hc 1 (fun e h => (he e h).le)
    · rw [← hp]
      exact lower c hl hz
  refine ⟨hval,⟨⟨_,hy,hval⟩,?_⟩,⟨⟨_,hz,by rw [hp,hval]⟩,?_⟩⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv,hp'⟩ := StandardSOS.exists_sa hr hw
    rw [← hp']
    exact lower c hl hv
  · rintro _ ⟨w,hw,rfl⟩
    exact lower c hl hw

#print axioms price_le
#print axioms exact_on_support
end GraphHierarchy
