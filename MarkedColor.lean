import TwoPort

/-!
# Marked complementary colors

Signed price tests give one mixture of complementary color pairs and repair sets.
The mixture obeys each edge limit and gives a mean mark equal to `t`.
-/

namespace RailBridge.TwoPort
open Finset

/-- Signed price tests give one mixture with edge limits and a mean mark equal to `t`. -/
theorem marked_colors {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {b : E → ℝ} {t : ℝ} (z : Finset E → ℝ)
    (hc : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∀ u : ℝ,
      ∃ s H : Finset E, EvenState g s ∧ Connected g (s ∪ H) ∧ Connected g (sᶜ ∪ H) ∧
        (∑ e ∈ H, w e) + z s * u ≤ (∑ e, b e * w e) + t * u) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (T H : I → Finset E),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j, EvenState g (T j)) ∧ (∀ j, Connected g (T j ∪ H j)) ∧
      (∀ j, Connected g ((T j)ᶜ ∪ H j)) ∧ (∀ e, Use p H e ≤ b e) ∧
      (∑ j, p j * z (T j)) = t := by
  classical
  let I := {a : Finset E × Finset E //
    EvenState g a.1 ∧ Connected g (a.1 ∪ a.2) ∧ Connected g (a.1ᶜ ∪ a.2)}
  let b' : E ⊕ Bool → ℝ := Sum.elim b (fun q => cond q t (-t))
  let L : I → E ⊕ Bool → ℝ := fun i =>
    Sum.elim (fun e => if e ∈ i.val.2 then 1 else 0) (fun q => cond q (z i.val.1) (-z i.val.1))
  have hload (w : E ⊕ Bool → ℝ) (hw : ∀ x, 0 ≤ w x) :
      ∃ i : I, ∑ x, L i x * w x ≤ ∑ x, b' x * w x := by
    obtain ⟨s, H, hs, hc1, hc2, hle⟩ :=
      hc (fun e => w (.inl e)) (fun e => hw (.inl e)) (w (.inr true) - w (.inr false))
    refine ⟨⟨(s, H), hs, hc1, hc2⟩, ?_⟩
    have hL : (∑ x, L ⟨(s, H), hs, hc1, hc2⟩ x * w x) =
        (∑ e ∈ H, w (.inl e)) + z s * (w (.inr true) - w (.inr false)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [L, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, ite_mul, one_mul,
        zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
      ring
    have hb : (∑ x, b' x * w x) =
        (∑ e, b e * w (.inl e)) + t * (w (.inr true) - w (.inr false)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [b', Sum.elim_inl, Sum.elim_inr, cond_true, cond_false]
      ring
    linarith
  obtain ⟨p, hp, hp1, hL⟩ := load_distribution (b := b') L hload
  refine ⟨I, inferInstance, p, fun j => j.val.1, fun j => j.val.2,
    hp, hp1, fun j => j.property.1, fun j => j.property.2.1, fun j => j.property.2.2, ?_, ?_⟩
  · intro e
    simpa only [Use, L, b', Sum.elim_inl, mul_ite, mul_one, mul_zero] using hL (.inl e)
  · have hle : (∑ j : I, p j * z j.val.1) ≤ t := by
      simpa only [L, b', Sum.elim_inr, cond_true] using hL (.inr true)
    have hge : -(∑ j : I, p j * z j.val.1) ≤ -t := by
      simpa only [L, b', Sum.elim_inr, cond_false, mul_neg, sum_neg_distrib] using hL (.inr false)
    linarith

#print axioms marked_colors

end RailBridge.TwoPort
