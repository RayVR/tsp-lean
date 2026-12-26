import PathSelector
import PathPieces
import CutObjectives

/-!
# Terminals for a partition into pairs

Put a new terminal between the two cities of each pair. Each of its two
incident weights must cover the removed edge. The two weights can differ.
-/

namespace PathMinimum

open Finset FractionalCuts CutObjectives

noncomputable section
variable {V B : Type} [Fintype V] [DecidableEq V]
  {m : V → V} {x : V → V → ℝ}

/-- The two cities with the same label are a city and its mate. -/
theorem pair_labels (hm : Function.Involutive m) (hn : ∀ v, m v ≠ v) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (b : V → B),
      Function.Surjective b ∧ (∀ w v, b w = b v ↔ w = v ∨ w = m v) ∧
      Fintype.card V = Fintype.card B * 2 := by
  classical
  let g (v : V) : Finset V := {v,m v}
  let b := Set.rangeFactorization g
  have ho : Function.Surjective b := Set.surjective_onto_range
  have he (w v) : b w = b v ↔ w = v ∨ w = m v := by
    change (⟨g w,_⟩ : Set.range g) = ⟨g v,_⟩ ↔ _
    rw [Subtype.mk.injEq]
    constructor
    · intro h
      have hw : w ∈ g v := h ▸ (show w ∈ g w by simp [g])
      simpa [g] using hw
    · rintro (rfl|rfl)
      · rfl
      simp [g,hm _,pair_comm]
  refine ⟨_,inferInstance,inferInstance,b,ho,he,?_⟩
  have ht (j) : ∑ w : V, (if b w = j then 1 else 0 : ℕ) = 2 := by
    obtain ⟨v,rfl⟩ := ho j
    rw [← sum_filter,show univ.filter (fun w => b w = b v) = {v,m v} by ext; simp [he],
      sum_pair (hn v).symm]
  have hs := sum_congr (s₁ := univ) rfl fun j _ => ht j
  rw [sum_comm] at hs
  simpa using hs

def offPairs (m : V → V) (x : V → V → ℝ) (v w : V) : ℝ :=
  if w = m v then 0 else x v w

omit [Fintype V] in
theorem offPairs_symm (hm : Function.Involutive m) (hs : ∀ v w, x v w = x w v) :
    ∀ v w, offPairs m x v w = offPairs m x w v := by
  intro v w
  have he : w = m v ↔ v = m w := by
    constructor <;> intro h <;> simp [h,hm _]
  simp only [offPairs,he,hs v w]

theorem offPairs_value (m : V → V) (x c : V → V → ℝ) :
    objective c (offPairs m x) + 1/2 * ∑ v, c v (m v) * x v (m v) = objective c x := by
  have he (v w) :
      c v w * x v w = c v w * offPairs m x v w +
        if m v = w then c v (m v) * x v (m v) else 0 := by
    by_cases h : m v = w
    · subst w
      simp [offPairs]
    simp [offPairs,h,Ne.symm h]
  unfold objective
  have hs (v : V) := sum_congr (s₁ := univ) rfl fun w _ => he v w
  have ht := sum_congr (s₁ := univ) rfl fun v _ => hs v
  rw [ht]
  simp [sum_add_distrib,mul_add]

variable [Fintype B] [DecidableEq B] {b : V → B} {a : V → ℝ}

private theorem terminals_only {U : Finset (V ⊕ B)}
    (ha : ∀ v, 0 ≤ a v) (hu : ∀ j, (∑ v, if b v = j then a v else 0) = 1)
    (hb : Even (Fintype.card B)) (ho : Odd (U ∩ terminals).card)
    (h : (∀ v, Sum.inl v ∈ U) ∨ (∀ v, Sum.inl v ∉ U)) :
    1 ≤ ∑ v, a v * delta U (.inl v) (.inr (b v)) := by
  obtain ⟨j,hj⟩ : ∃ j : B, ∀ v : V, delta U (.inl v) (.inr j) = 1 := by
    rcases h with h|h
    · obtain ⟨j,hj⟩ : ∃ j, Sum.inr j ∉ U := by
        by_contra! ha
        have hs : terminals ⊆ U := image_subset_iff.mpr (fun j _ => ha j)
        rw [inter_eq_right.mpr hs,terminals,card_image_of_injective _ Sum.inr_injective,
          card_univ] at ho
        exact (Nat.not_even_iff_odd.mpr ho) hb
      exact ⟨j,fun v => by simp [delta,h,hj]⟩
    obtain ⟨w,hw⟩ := card_pos.mp ho.pos
    obtain ⟨hw,he⟩ := mem_inter.mp hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact ⟨j,fun v => by simp [delta,h,hw]⟩
  refine (hu j).ge.trans (sum_le_sum fun v _ => ?_)
  by_cases hv : b v = j
  · simp [hv,hj v]
  simpa [hv] using mul_nonneg (ha v) (delta_nonneg U (.inl v) (.inr (b v)))

/-- Deleting each pair and installing terminal links preserves all required cuts. -/
theorem pair_terminals (hm : Function.Involutive m) (hbm : ∀ v, b (m v) = b v)
    (hb : Even (Fintype.card B)) (hx : SubtourFeasible x)
    (ha : ∀ v, 0 ≤ a v) (hu : ∀ j, (∑ v, if b v = j then a v else 0) = 1)
    (hl : ∀ v, x v (m v) ≤ 2 * a v)
    (U : Finset (V ⊕ B)) (ho : Odd (U ∩ terminals).card) :
    2 ≤ cutWeight (withTerminals b a (offPairs m x)) U := by
  rw [← objective_delta (withTerminals_symm (offPairs_symm hm hx.symm) b a),
    withTerminals_value _ _ _ _ (delta_symm _)]
  let S := univ.filter fun v => Sum.inl v ∈ U
  have he : (fun v w => delta U (.inl v) (.inl w)) = delta S := by
    funext v w
    simp [delta,S]
  rw [he]
  by_cases h : (∀ v : V, Sum.inl v ∈ U) ∨ (∀ v : V, Sum.inl v ∉ U)
  · have hnon : 0 ≤ objective (delta S) (offPairs m x) := by
      unfold objective
      exact mul_nonneg (by norm_num) (sum_nonneg fun v _ => sum_nonneg fun w _ =>
        mul_nonneg (delta_nonneg S v w) (by unfold offPairs; split; exact le_rfl; exact hx.nonneg v w))
    linarith [terminals_only ha hu hb ho h]
  push_neg at h
  obtain ⟨⟨u,hu'⟩,⟨v,hv⟩⟩ := h
  have hS := hx.subtour S ⟨v,by simp [S,hv]⟩ (fun hh => hu' (mem_filter.mp
    (show u ∈ S by rw [hh]; exact mem_univ u)).2)
  rw [← objective_delta hx.symm,← offPairs_value m x] at hS
  let f (v : V) := a v * delta U (.inl v) (.inr (b v))
  have hstep (i : V) : delta S i (m i) * x i (m i) ≤ 2 * (f i + f (m i)) := by
    have h₁ := mul_le_mul_of_nonneg_left (hl i) (delta_nonneg U (.inl i) (.inr (b i)))
    have h₂ := mul_le_mul_of_nonneg_left (hl (m i)) (delta_nonneg U (.inl (m i)) (.inr (b i)))
    rw [hm,hx.symm (m i)] at h₂
    have h₃ := mul_le_mul_of_nonneg_right
      (delta_triangle U (.inl i) (.inr (b i)) (.inl (m i))) (hx.nonneg i (m i))
    rw [delta_symm U (.inr (b i))] at h₃
    simp only [← he,f,hbm]
    linarith only [h₁,h₂,h₃]
  have hall := sum_le_sum (s := univ) fun i _ => hstep i
  have hsum : ∑ i, f (m i) = ∑ i, f i := (Equiv.mk m m hm hm).sum_comp f
  rw [← mul_sum,sum_add_distrib,hsum] at hall
  unfold f at hall
  linarith only [hall,hS]

#print axioms offPairs_value
#print axioms pair_terminals

end
end PathMinimum
