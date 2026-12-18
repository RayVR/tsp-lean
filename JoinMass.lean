import MixedFarkas

/-!
# The mass test for boundary states

Each state has at most one partition of the contacts.
The two states are compatible if they have no common partition.
-/

namespace RailBridge.Join

open Finset
open scoped Matrix

noncomputable section

variable {I J A : Type} [Fintype I] [Fintype J]

def Compatible (L : I → A → Prop) (R : J → A → Prop) (i : I) (j : J) : Prop :=
  ∀ a, L i a → ¬ R j a

open Classical in
theorem joint_iff (L : I → A → Prop) (R : J → A → Prop)
    (hl : ∀ i a b, L i a → L i b → a = b)
    (hr : ∀ j a b, R j a → R j b → a = b)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    (∃ w : I → J → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = p i) ∧ (∀ j, ∑ i, w i j = q j) ∧
      ∀ i j, 0 < w i j → Compatible L R i j) ↔
    ∀ a, (∑ i, if L i a then p i else 0) + (∑ j, if R j a then q j else 0) ≤ 1 := by
  classical
  constructor
  · rintro ⟨w, hw, hu, hv, hwc⟩ a
    have he : ∑ i, ∑ j, w i j = 1 := by simp only [hu, hp1]
    simp_rw [← hu, ← hv, Finset.ite_sum_zero]
    rw [sum_comm (f := fun j i => if R j a then w i j else 0), ← sum_add_distrib, ← he]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hi := hw i j
    split_ifs with h k
    · exact add_le_of_nonpos_right (le_of_not_gt fun hpos => hwc i j hpos a h k)
    all_goals linarith
  intro h
  haveI : Nonempty I := by
    apply Classical.byContradiction
    intro hi
    haveI : IsEmpty I := not_nonempty_iff.mp hi
    simp at hp1
  haveI : Nonempty J := by
    apply Classical.byContradiction
    intro hj
    haveI : IsEmpty J := not_nonempty_iff.mp hj
    simp at hq1
  let g : I × J → I ⊕ J → ℝ := fun t s =>
    if Compatible L R t.1 t.2 then
      Sum.elim (fun i => if i = t.1 then 1 else 0) (fun j => if j = t.2 then 1 else 0) s
    else 0
  let b : Unit → I ⊕ J → ℝ := fun _ => Sum.elim (fun i => -p i) (fun j => -q j)
  have halt (d : I ⊕ J → ℝ) (hd : ∀ t, 0 ≤ g t ⬝ᵥ d) : ∃ t, b t ⬝ᵥ d ≤ 0 := by
    let u := fun i => d (.inl i)
    let v := fun j => d (.inr j)
    have hadj (i j) (hc : Compatible L R i j) : 0 ≤ u i + v j := by
      simpa [g, dotProduct, Fintype.sum_sum_type, hc, ite_mul, u, v] using hd (i, j)
    refine ⟨(), ?_⟩
    suffices hs : 0 ≤ (∑ i, p i * u i) + ∑ j, q j * v j by
      simp only [b, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
        sum_neg_distrib]
      unfold u v at hs
      linarith
    obtain ⟨i, _, hi⟩ := exists_min_image univ u univ_nonempty
    obtain ⟨j, _, hj⟩ := exists_min_image univ v univ_nonempty
    by_cases hmin : 0 ≤ u i + v j
    · have h₁ := sum_le_sum (s := univ) fun x hx => mul_le_mul_of_nonneg_left (hi x hx) (hp x)
      have h₂ := sum_le_sum (s := univ) fun y hy => mul_le_mul_of_nonneg_left (hj y hy) (hq y)
      rw [← sum_mul, hp1, one_mul] at h₁
      rw [← sum_mul, hq1, one_mul] at h₂
      linarith
    have hn : ¬ Compatible L R i j := fun hc => hmin (hadj i j hc)
    unfold Compatible at hn
    push_neg at hn
    obtain ⟨a, hia, hja⟩ := hn
    let t := -(u i + v j)
    have ht : 0 ≤ t := neg_nonneg.mpr (le_of_not_ge hmin)
    have h₁ (x) : p x * (-v j) - (if L x a then p x else 0) * t ≤ p x * u x := by
      by_cases hx : L x a
      · rw [if_pos hx, ← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (hp x)
        unfold t
        linarith [hi x (mem_univ x)]
      · have hc : Compatible L R x j := by
          intro s hs hs'
          exact hx ((hr j s a hs' hja) ▸ hs)
        rw [if_neg hx, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [hadj x j hc]) (hp x)
    have h₂ (y) : q y * (-u i) - (if R y a then q y else 0) * t ≤ q y * v y := by
      by_cases hy : R y a
      · rw [if_pos hy, ← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (hq y)
        unfold t
        linarith [hj y (mem_univ y)]
      · have hc : Compatible L R i y := by
          intro s hs hs'
          exact hy ((hl i s a hs hia) ▸ hs')
        rw [if_neg hy, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [hadj i y hc]) (hq y)
    have hu := sum_le_sum (s := univ) fun x _ => h₁ x
    have hv := sum_le_sum (s := univ) fun y _ => h₂ y
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hp1] at hu
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hq1] at hv
    have hm := mul_le_mul_of_nonneg_right (h a) ht
    rw [add_mul] at hm
    linarith only [hu, hv, hm, show t = -(u i + v j) from rfl]
  obtain ⟨z, w, hz, _, hw, he⟩ := MixedFarkas.mixed_alternative g b halt
  rw [Fintype.sum_unique] at hw
  let W := fun i j => if Compatible L R i j then z (i, j) else 0
  refine ⟨W, fun i j => ?_, fun i => ?_, fun j => ?_, fun i j hij => ?_⟩
  · unfold W
    split
    · exact hz _
    · exact le_rfl
  · have hf (x y) : z (x,y) * g (x,y) (.inl i) = if i = x then W x y else 0 := by
      simp only [g, W, Sum.elim_inl]
      split_ifs <;> simp
    have hrow := he (.inl i)
    simp only [Fintype.sum_unique, hw, b, Sum.elim_inl, one_mul, Fintype.sum_prod_type,
      hf, Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true] at hrow
    linarith
  · have hf (x y) : z (x,y) * g (x,y) (.inr j) = if j = y then W x y else 0 := by
      simp only [g, W, Sum.elim_inr]
      split_ifs <;> simp
    have hcol := he (.inr j)
    simp only [Fintype.sum_unique, hw, b, Sum.elim_inr, one_mul, Fintype.sum_prod_type,
      hf, sum_ite_eq, mem_univ, if_true] at hcol
    linarith
  · apply Classical.byContradiction
    intro hn
    simp [W, hn] at hij

#print axioms joint_iff

end
end RailBridge.Join
