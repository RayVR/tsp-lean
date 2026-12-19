import RailWalkCover

/-!
# A common step on each rail

Suppose at most k members omit a step on a given rail.
Each member can omit at most one step on that rail.
A rail with more than k steps has a step that all members use.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {k n : ℕ}

private theorem common_step (hn : k < n) (a : Fin (3 * k) → Fin n → ℕ)
    (hz : ∀ j s t, a j s = 0 → a j t = 0 → s = t)
    (hm : (univ.filter fun j => ∃ s, a j s = 0).card ≤ k) :
    ∃ s, ∀ j, 0 < a j s := by
  by_contra! h
  have low (s) : 1 ≤ (univ.filter fun j => a j s = 0).card := by
    obtain ⟨j, hj⟩ := h s
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have high (j) : (univ.filter fun s => a j s = 0).card ≤
      if ∃ s, a j s = 0 then 1 else 0 := by
    split
    · exact card_le_one.mpr fun s hs t ht => hz j s t (mem_filter.mp hs).2 (mem_filter.mp ht).2
    next he =>
      rw [filter_eq_empty_iff.mpr (fun s _ hs => he ⟨s, hs⟩), card_empty]
  have hl := sum_le_sum (s := univ) fun s _ => low s
  have hu := sum_le_sum (s := univ) fun j _ => high j
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hl
  rw [← card_filter] at hu
  simp only [card_filter] at hl hu hm
  rw [sum_comm] at hl
  exact (not_le_of_gt hn) ((hl.trans hu).trans hm)

theorem cover_of_omissions {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} (hn : k < n) (a : Fin (3 * k) → I → Fin n → ℕ)
    (ha : ∀ j, RailCuts R (a j))
    (hb : ∀ i s, (∑ j, a j i s) ≤ 4 * k)
    (hm : ∀ i, (univ.filter fun j => ∃ s, a j i s = 0).card ≤ k) :
    Cover R k := by
  let t : Fin n := ⟨0, by omega⟩
  let D := fun j => univ.filter fun i => a j i t % 2 = 0
  apply cover_of_hits D
  · intro i
    have hz (j s u) (h : a j i s = 0) (h' : a j i u = 0) : s = u := by
      by_contra hne
      have := ((ha j).1 i s u hne).1
      omega
    obtain ⟨s, hs⟩ := common_step hn (fun j => a j i) hz (hm i)
    have hstep (j) : 1 + (if i ∈ D j then 1 else 0) ≤ a j i s := by
      have hp : a j i t % 2 = a j i s % 2 := by
        by_cases h : t = s
        · rw [h]
        have := ((ha j).1 i t s h).2
        omega
      have := hs j
      simp only [D, mem_filter, mem_univ, true_and]
      split <;> omega
    have hh := (sum_le_sum (s := univ) fun j _ => hstep j).trans (hb i s)
    rw [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hh
    omega
  · intro j p
    have := (ha j).2 p t
    simp only [Hits, D, mem_filter, mem_univ, true_and]
    split_ifs <;> omega

#print axioms cover_of_omissions

end
end RailBridge.Subdivision
