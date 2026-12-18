import ThirdsPoint
import MatchingDecomposition

/-!
# A cheap set of rail edges

Select a perfect matching of the support with rail cost at most
the average rail cost of the mixture.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cheap_rails (C : Equiv.Perm (I × Bool))
    (hC : ∀ j, j.1 ≠ (C j).1) (hx : OddMatching.Point (capThirds C))
    (w : I → ℝ) :
    ∃ D : Finset I, 3 * ∑ i ∈ D, w i ≤ ∑ i, w i ∧
      ∀ f : I × Bool → ZMod 2, (∀ j, f j = f (C j)) →
        ∑ j, f j = ∑ i ∈ D, (f (i, false) + f (i, true)) := by
  classical
  obtain ⟨K, hK, p, M, hp, hpsum, hM, hvalue⟩ := OddMatching.Point.mixture hx
  let railCost : K → ℝ := fun k ↦
    ∑ i, w i * M k (i, false) (i, true) / 2
  have hrail (i : I) : capThirds C (i, false) (i, true) = 2 / 3 := by
    have hfalse : (i, true) ≠ C (i, false) := fun h ↦
      hC (i, false) (by simpa using congrArg Prod.fst h)
    have hfalse' : (i, false) ≠ C (i, true) := fun h ↦
      hC (i, true) (by simpa using congrArg Prod.fst h)
    simp [capThirds, hfalse, hfalse']
  have havg : ∑ k, p k * railCost k = (1 / 3) * ∑ i, w i := by
    calc
      ∑ k, p k * railCost k =
          ∑ i, (w i / 2) * ∑ k, p k * M k (i, false) (i, true) := by
            simp only [railCost, mul_sum, sum_mul, sum_div]
            rw [sum_comm]
            apply sum_congr rfl
            intro i _
            apply sum_congr rfl
            intro k _
            ring
      _ = ∑ i, (w i / 2) * capThirds C (i, false) (i, true) := by
            apply sum_congr rfl
            intro i _
            rw [hvalue]
      _ = (1 / 3) * ∑ i, w i := by
            simp_rw [hrail]
            rw [mul_sum]
            apply sum_congr rfl
            intro i _
            ring
  have hpne : ∃ k, 0 < p k := by
    by_cases hn : ∃ k, 0 < p k
    · exact hn
    · have hnonpos : ∀ k, p k ≤ 0 := fun k ↦ not_lt.mp (fun hk ↦ hn ⟨k, hk⟩)
      have hz : ∑ k, p k ≤ 0 := sum_nonpos fun k _ ↦ hnonpos k
      exact False.elim (by linarith)
  have hcheap : ∃ k, 0 < p k ∧ 3 * railCost k ≤ ∑ i, w i := by
    by_cases hn : ∃ k, 0 < p k ∧ 3 * railCost k ≤ ∑ i, w i
    · exact hn
    · have hbad : ∀ k, 0 < p k → ∑ i, w i < 3 * railCost k := by
        intro k hk
        exact lt_of_not_ge (fun hle ↦ hn ⟨k, hk, hle⟩)
      let q : K → ℝ := fun k ↦ p k * (3 * railCost k - ∑ i, w i)
      have hqnonneg (k : K) : 0 ≤ q k := by
        by_cases hpk : p k = 0
        · simp [q, hpk]
        · have hpkpos : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hpk)
          exact mul_nonneg hpkpos.le (sub_nonneg.mpr (hbad k hpkpos).le)
      obtain ⟨k, hk⟩ := hpne
      have hqpos : 0 < q k := mul_pos hk (sub_pos.mpr (hbad k hk))
      have hsumpos : 0 < ∑ k, q k :=
        sum_pos' (fun k _ ↦ hqnonneg k) ⟨k, mem_univ k, hqpos⟩
      have hsumzero : ∑ k, q k = 0 := by
        calc
          ∑ k, q k = ∑ k, (3 * (p k * railCost k) - p k * ∑ i, w i) := by
            apply sum_congr rfl
            intro l _
            simp only [q]
            ring
          _ = 3 * (∑ k, p k * railCost k) - (∑ k, p k) * ∑ i, w i := by
            rw [sum_sub_distrib, mul_sum, sum_mul]
          _ = 0 := by rw [havg, hpsum]; ring
      exact False.elim (ne_of_gt hsumpos hsumzero)
  obtain ⟨k, hpk, hkcost⟩ := hcheap
  let mate : I × Bool → I × Bool := fun a ↦
    Classical.choose ((hM k).exists_mate a)
  have hmate (a : I × Bool) : M k a (mate a) = 2 :=
    (Classical.choose_spec ((hM k).exists_mate a)).1
  have hmate_unique (a b : I × Bool) (hab : M k a b = 2) : mate a = b :=
    ((Classical.choose_spec ((hM k).exists_mate a)).2 b hab).symm
  have hmate_inv : Function.Involutive mate := by
    intro a
    exact hmate_unique (mate a) a ((hM k).symm a (mate a) ▸ hmate a)
  have hmate_ne (a : I × Bool) : mate a ≠ a := by
    intro ha
    have hm := hmate a
    rw [ha, (hM k).diag] at hm
    norm_num at hm
  let flip : I × Bool → I × Bool := fun a ↦ (a.1, !a.2)
  have hflip_inv : Function.Involutive flip := by
    rintro ⟨i, b⟩
    cases b <;> rfl
  have hsupported (a : I × Bool) :
      mate a = C a ∨ a = C (mate a) ∨ mate a = flip a := by
    have hle : p k * M k a (mate a) ≤
        ∑ l, p l * M l a (mate a) := by
      exact single_le_sum (fun l _ ↦ mul_nonneg (hp l) ((hM l).nonneg _ _)) (mem_univ k)
    rw [hmate, hvalue] at hle
    by_cases hn : mate a = C a ∨ a = C (mate a) ∨ mate a = flip a
    · exact hn
    · have h₁ : mate a ≠ C a := fun h ↦ hn (Or.inl h)
      have h₂ : a ≠ C (mate a) := fun h ↦ hn (Or.inr (Or.inl h))
      have h₃ : mate a ≠ flip a := fun h ↦ hn (Or.inr (Or.inr h))
      simp [capThirds, flip] at h₃
      simp [capThirds, flip, h₁, h₂, h₃] at hle
      linarith
  let D : Finset I := univ.filter fun i ↦ M k (i, false) (i, true) = 2
  have hcostD : railCost k = ∑ i ∈ D, w i := by
    simp only [railCost, D, sum_filter]
    apply sum_congr rfl
    intro i _
    rcases (hM k).entries (i, false) (i, true) with hzero | htwo
    · simp [hzero]
    · simp [htwo]
  refine ⟨D, ?_, ?_⟩
  · rw [← hcostD]
    exact hkcost
  intro f hf
  have hrail_iff (a : I × Bool) : mate a = flip a ↔ a.1 ∈ D := by
    rcases a with ⟨i, b⟩
    cases b
    · simp only [flip, Bool.not_false, D, mem_filter, mem_univ, true_and]
      constructor
      · intro hm
        have hv := hmate (i, false)
        rw [hm] at hv
        exact hv
      · exact fun hm ↦ hmate_unique (i, false) (i, true) hm
    · simp only [flip, Bool.not_true, D, mem_filter, mem_univ, true_and]
      constructor
      · intro hm
        have hv := hmate (i, true)
        rw [hm, (hM k).symm] at hv
        exact hv
      · intro hm
        exact hmate_unique (i, true) (i, false) ((hM k).symm _ _ ▸ hm)
  let A : Finset (I × Bool) := univ.filter fun a ↦ mate a ≠ flip a
  have hAsum : ∑ a ∈ A, f a = 0 := by
    apply sum_involution (fun a _ ↦ mate a)
    · intro a ha
      have hane : mate a ≠ flip a := by
        simpa only [A, mem_filter, mem_univ, true_and] using ha
      have hcap : mate a = C a ∨ a = C (mate a) := by
        rcases hsupported a with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hane h)
      have hfa : f a = f (mate a) := hcap.elim
        (fun h ↦ (hf a).trans (congrArg f h.symm))
        (fun h ↦ (congrArg f h).trans (hf (mate a)).symm)
      rw [hfa, ← two_mul]
      rw [show (2 : ZMod 2) = 0 by exact ZMod.natCast_self 2, zero_mul]
    · exact fun a _ _ ↦ hmate_ne a
    · intro a ha
      simp only [A, mem_filter, mem_univ, true_and] at ha ⊢
      intro hm
      have h : a = flip (mate a) := (hmate_inv a).symm.trans hm
      have this : flip a = mate a :=
        (congrArg flip h).trans (hflip_inv (mate a))
      exact ha this.symm
    · exact fun a _ ↦ hmate_inv a
  have hparts := sum_sdiff (s₁ := A) (s₂ := (univ : Finset (I × Bool)))
      (subset_univ A) (f := f)
  have houtside : ∑ a ∈ univ \ A, f a = ∑ a, f a := by
    rw [← hparts, hAsum, add_zero]
  have hset : univ \ A = univ.filter fun a ↦ a.1 ∈ D := by
    ext a
    simp only [mem_sdiff, mem_univ, A, mem_filter, true_and, not_not]
    exact hrail_iff a
  rw [← houtside, hset, sum_filter, Fintype.sum_prod_type]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ D
  · have hi' : M k (i, false) (i, true) = 2 := by simpa [D] using hi
    simp [hi, hi', add_comm]
  · have hi' : M k (i, false) (i, true) ≠ 2 := by simpa [D] using hi
    simp [hi, hi', add_comm]

#print axioms cheap_rails

end

end RailBridge
