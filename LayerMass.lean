import LayerMean

/-!
The empty set has weight one before normalization.
At each positive size `m`, divide the interpolation weight by `D*m-1`.
This gives the cut inequality and an upper bound on the mean number of active layers.
-/

namespace DirectedGap
open Finset

noncomputable section

variable {L d D : ℕ}

private theorem mean_le {m : ℕ} {f g : Finset (Fin L) → ℝ}
    (h : ∀ S, S.card = m → f S ≤ g S) : layerMean L m f ≤ layerMean L m g := by
  unfold layerMean
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun S hS => h S (mem_powersetCard.mp hS).2) (by positivity)

private theorem mean_eq {m : ℕ} (hm : m ≤ L) (f : Finset (Fin L) → ℝ)
    (c : ℝ) (h : ∀ S, S.card = m → f S = c) : layerMean L m f = c := by
  have h₁ := mean_le (m := m) (f := f) (g := fun _ => c) (fun S hs => (h S hs).le)
  have h₂ := mean_le (m := m) (f := fun _ => c) (g := f) (fun S hs => (h S hs).ge)
  exact (le_antisymm h₁ h₂).trans (layerMean_const hm c)

/-- One positive linear functional suffices for all cuts and all tests. -/
theorem layer_mass (L d D : ℕ) (hD : 2 ≤ D) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (hm : ∀ j ∈ range (d+1), 1 ≤ m j ∧ m j ≤ L)
    (hγ : ∀ j, 0 ≤ γ j) (η : ℝ) (hη : 0 ≤ η)
    (hs : ∑ j ∈ range (d+1), γ j ≤ 1 + η) :
    ∃ μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ,
      μ 1 = 1 ∧
      (∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f) ∧
      (D:ℝ) * μ (fun S => (S.card:ℝ)) ≤ 1 + η ∧
      ∀ g f : Finset (Fin L) → ℝ,
        ((∀ S, S = ∅ ∨ (∃ j, S.card = m j) → 1 ≤ g S) ∨
          ∀ S, (D:ℝ) * S.card ≤ g S) →
        (∀ S, 0 ≤ f S) →
        f ∅ ≤ (∑ j ∈ range (d+1), γ j * layerMean L (m j) f) →
        0 ≤ μ (fun S => f S * (g S - 1)) := by
  let J := range (d+1)
  let b := fun j => γ j / ((D:ℝ) * m j - 1)
  let Z := 1 + ∑ j ∈ J, b j
  have hd (j : ℕ) (hj : j ∈ J) : 0 < (D:ℝ) * m j - 1 := by
    have h : 1 < D * m j := lt_of_lt_of_le (by decide : 1 < 2 * 1)
      (Nat.mul_le_mul hD (hm j hj).1)
    exact sub_pos.mpr (by exact_mod_cast h)
  have hb (j : ℕ) (hj : j ∈ J) : 0 ≤ b j := div_nonneg (hγ j) (hd j hj).le
  have hc (j : ℕ) (hj : j ∈ J) : b j * ((D:ℝ) * m j - 1) = γ j :=
    div_mul_cancel₀ _ (hd j hj).ne'
  have hz : 1 ≤ Z := le_add_of_nonneg_right (sum_nonneg hb)
  have hz' : 0 < Z := zero_lt_one.trans_le hz
  let μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => (f ∅ + ∑ j ∈ J, b j * layerMean L (m j) f) / Z
    map_add' := by
      intro f g
      have ha (j : ℕ) : layerMean L (m j) (f+g) =
          layerMean L (m j) f + layerMean L (m j) g := layerMean_sum _ _ f g
      simp only [Pi.add_apply,ha,mul_add,sum_add_distrib]
      ring
    map_smul' := by
      intro a f
      have ha (j : ℕ) : layerMean L (m j) (a • f) =
          a * layerMean L (m j) f := layerMean_smul _ _ _ _
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,ha,mul_left_comm (b _) a,← mul_sum]
      ring }
  refine ⟨μ,?_,?_,?_,?_⟩
  · have hsum : ∑ j ∈ J, b j * layerMean L (m j) 1 = ∑ j ∈ J, b j := by
      refine sum_congr rfl fun j hj => ?_
      exact (congrArg (b j * ·) (layerMean_const (hm j hj).2 1)).trans (mul_one _)
    change (1 + ∑ j ∈ J, b j * layerMean L (m j) 1) / Z = 1
    rw [hsum]
    exact div_self hz'.ne'
  · intro f hf
    exact div_nonneg (add_nonneg (hf ∅)
      (sum_nonneg fun j hj => mul_nonneg (hb j hj) (layerMean_nonneg hf))) hz'.le
  · have hs' : (D:ℝ) * (∑ j ∈ J, b j * layerMean L (m j) (fun S => (S.card:ℝ))) =
        (∑ j ∈ J, b j) + ∑ j ∈ J, γ j := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mean_eq (hm j hj).2 _ (m j) (fun S h => by simp [h])]
      linarith only [hc j hj]
    change (D:ℝ) * (((∅ : Finset (Fin L)).card +
      ∑ j ∈ J, b j * layerMean L (m j) (fun S => (S.card:ℝ))) / Z) ≤ _
    rw [card_empty,Nat.cast_zero,zero_add,← mul_div_assoc,div_le_iff₀ hz',hs']
    change ∑ j ∈ J, γ j ≤ 1 + η at hs
    have hη' := le_mul_of_one_le_right hη hz
    dsimp only [Z] at hη' ⊢
    linarith only [hs,hη']
  · intro g f hg hf hbound
    let t := fun S => f S * (g S - 1)
    change 0 ≤ (t ∅ + ∑ j ∈ J, b j * layerMean L (m j) t) / Z
    apply div_nonneg _ hz'.le
    rcases hg with hcut|hcut
    · have ht : 0 ≤ t ∅ := mul_nonneg (hf _) (sub_nonneg.mpr (hcut ∅ (.inl rfl)))
      refine add_nonneg ht (sum_nonneg fun j hj => mul_nonneg (hb j hj) ?_)
      rw [← layerMean_zero L (m j)]
      exact mean_le fun S hS => mul_nonneg (hf _)
        (sub_nonneg.mpr (hcut S (.inr ⟨j,hS⟩)))
    · have ht : -f ∅ ≤ t ∅ := by
        have h0 := hcut ∅
        simp at h0
        dsimp [t]
        nlinarith only [mul_nonneg (hf ∅) h0]
      have he (j : ℕ) (hj : j ∈ J) :
          γ j * layerMean L (m j) f ≤ b j * layerMean L (m j) t := by
        rw [← hc j hj,mul_assoc,← layerMean_smul]
        refine mul_le_mul_of_nonneg_left (mean_le ?_) (hb j hj)
        intro S hS
        have hv := hcut S
        rw [hS] at hv
        exact (mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hv 1) (hf S))
      have htotal := hbound.trans (sum_le_sum he)
      linarith

#print axioms layer_mass

end
end DirectedGap
