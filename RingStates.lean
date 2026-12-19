import RingFlow

/-!
# Shortest state sequence in an open ring flow

A unit flow on states opens at column `b`.
Each state has a left label `L` and a right label `R`.
The sum of weights for each label pair `(L, R)` gives a flow on labels.
The theorem `ring_flow_support` gives a label path of positive weight.
A minimum cost state for each step gives a state sequence of positive weight.
The cost of this sequence is less than or equal to the weighted cost of the flow.
-/

namespace PrismBarrier

open scoped BigOperators

section StateFlow

open scoped Classical

private theorem sum_group_right {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (L R : ι → α) (f : ι → ℝ) (a : α) :
    (∑ t : α, ∑ s : ι, if L s = a ∧ R s = t then f s else 0) =
      ∑ s : ι, if L s = a then f s else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hL : L s = a
  · simp [hL, Fintype.sum_ite_eq]
  · simp [hL]

private theorem sum_group_left {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (L R : ι → α) (f : ι → ℝ) (t : α) :
    (∑ a : α, ∑ s : ι, if L s = a ∧ R s = t then f s else 0) =
      ∑ s : ι, if R s = t then f s else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hR : R s = t
  · simp [hR, Fintype.sum_ite_eq]
  · simp [hR]

private theorem sum_group_pair {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (L R : ι → α) (f : ι → ℝ) :
    (∑ a : α, ∑ t : α, ∑ s : ι, if L s = a ∧ R s = t then f s else 0) =
      ∑ s : ι, f s := by
  simp_rw [sum_group_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Fintype.sum_ite_eq (L s) fun _ => f s

/-- Find a state sequence of positive weight for column state types in an open ring flow. -/
theorem state_flow_dep {n : ℕ} [NeZero n] {I : Fin n → Type*} {A : Type*}
    [∀ i, Fintype (I i)] [Fintype A] [DecidableEq A]
    (b : Fin n) (μ d : ∀ i, I i → ℝ) (L R : ∀ i, I i → A)
    (hn : ∀ i s, 0 ≤ μ i s) (hu : ∀ i, ∑ s, μ i s = 1)
    (hf : ∀ i a, i + 1 ≠ b →
      (∑ s, if R i s = a then μ i s else 0) =
      ∑ s, if L (i + 1) s = a then μ (i + 1) s else 0) :
    ∃ t : ∀ i, I i,
      (∀ i, i + 1 ≠ b → R i (t i) = L (i + 1) (t (i + 1))) ∧
      (∀ i, 0 < μ i (t i)) ∧
      (∑ i, d i (t i)) ≤ ∑ i, ∑ s, μ i s * d i s := by
  let w : Fin n → A → A → ℝ := fun i a t =>
    ∑ s : I i, if L i s = a ∧ R i s = t then μ i s else 0
  let S : ∀ i, A → A → Finset (I i) := fun i a t =>
    Finset.univ.filter fun s => L i s = a ∧ R i s = t ∧ 0 < μ i s
  let c : Fin n → A → A → ℝ := fun i a t =>
    if h : (S i a t).Nonempty then (S i a t).inf' h (d i) else 0
  have hw : ∀ i a t, 0 ≤ w i a t := by
    intro i a t
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs
    · exact hn i s
    · exact le_rfl
  have hunit : ∑ a, ∑ t, w b a t = 1 := by
    simpa only [w, hu b] using sum_group_pair (L b) (R b) (μ b)
  have hflow : ∀ i t, i + 1 ≠ b → (∑ a, w i a t) = ∑ a, w (i + 1) t a := by
    intro i t hne
    calc
      ∑ a, w i a t = ∑ s, if R i s = t then μ i s else 0 :=
        sum_group_left (L i) (R i) (μ i) t
      _ = ∑ s, if L (i + 1) s = t then μ (i + 1) s else 0 := hf i t hne
      _ = ∑ a, w (i + 1) t a := (sum_group_right (L (i + 1)) (R (i + 1)) (μ (i + 1)) t).symm
  obtain ⟨u, v, hmatch, hsupp, hcost⟩ := ring_flow_support b w c hw hunit hflow
  have hS_ne : ∀ i, (S i (u i) (v i)).Nonempty := by
    intro i
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∀ s : I i, (if L i s = u i ∧ R i s = v i then μ i s else 0) = 0 := by
      intro s
      split_ifs with hLR
      · have hns : s ∉ S i (u i) (v i) := by simp [h]
        have hle : μ i s ≤ 0 := by
          by_contra hpos
          push_neg at hpos
          exact hns (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hLR.1, hLR.2, hpos⟩)
        exact le_antisymm hle (hn i s)
      · rfl
    have hsum : w i (u i) (v i) = 0 := Finset.sum_eq_zero fun s _ => hz s
    linarith [hsupp i]
  have hex : ∀ i, ∃ s : I i,
      L i s = u i ∧ R i s = v i ∧ 0 < μ i s ∧ d i s = c i (u i) (v i) := by
    intro i
    obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' (hS_ne i) (d i)
    have hmem := (Finset.mem_filter.mp hs).2
    refine ⟨s, hmem.1, hmem.2.1, hmem.2.2, ?_⟩
    simp only [c, dif_pos (hS_ne i)]
    exact hmin.symm
  let t : ∀ i, I i := fun i => Classical.choose (hex i)
  have ht : ∀ i,
      L i (t i) = u i ∧ R i (t i) = v i ∧ 0 < μ i (t i) ∧ d i (t i) = c i (u i) (v i) :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨t, ?_, fun i => (ht i).2.2.1, ?_⟩
  · intro i hne
    rw [(ht i).2.1, (ht (i + 1)).1]
    exact hmatch i hne
  · have hstep : ∀ i, (∑ a, ∑ r, w i a r * c i a r) ≤ ∑ s, μ i s * d i s := by
      intro i
      calc
        ∑ a, ∑ r, w i a r * c i a r
            = ∑ a, ∑ r, ∑ s : I i, (if L i s = a ∧ R i s = r then μ i s else 0) * c i a r := by
                simp_rw [w, Finset.sum_mul]
        _ ≤ ∑ a, ∑ r, ∑ s : I i, if L i s = a ∧ R i s = r then μ i s * d i s else 0 := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun r _ =>
                Finset.sum_le_sum fun s _ => ?_
              split_ifs with hLR
              · rcases eq_or_lt_of_le (hn i s) with h0 | hpos
                · rw [← h0, zero_mul, zero_mul]
                · have hs : s ∈ S i a r :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ s, hLR.1, hLR.2, hpos⟩
                  have hne : (S i a r).Nonempty := ⟨s, hs⟩
                  have hle : c i a r ≤ d i s := by
                    simp only [c, dif_pos hne]
                    exact Finset.inf'_le (d i) hs
                  exact mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
              · simp
        _ = ∑ s : I i, μ i s * d i s :=
              sum_group_pair (L i) (R i) (fun s => μ i s * d i s)
    calc
      ∑ i, d i (t i) = ∑ i, c i (u i) (v i) :=
        Finset.sum_congr rfl fun i _ => (ht i).2.2.2
      _ ≤ ∑ i, ∑ a, ∑ r, w i a r * c i a r := hcost
      _ ≤ ∑ i, ∑ s, μ i s * d i s := Finset.sum_le_sum fun i _ => hstep i

end StateFlow

#print axioms state_flow_dep

end PrismBarrier
