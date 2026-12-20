import ParityMixture

namespace RailBridge

open Finset

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {g : E → V × V} {b : E → ℝ}

/-- An edge in the connector can help the one color that does not have it. -/
theorem complementary_price_iff (hall : Connected g univ) (he : EvenState g univ) :
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ s h : Finset E, EvenState g s ∧ Connected g (s ∪ h) ∧ Connected g (sᶜ ∪ h) ∧
        (∑ e ∈ h, w e) ≤ ∑ e, b e * w e) ↔
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (T : I × Bool → Finset E),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ a, EvenState g (T a)) ∧
      (∀ i, T (i, true) = (T (i, false))ᶜ) ∧
      PartitionBounds (fun _ => g) T (fun a => p a.1) b := by
  classical
  constructor
  · intro hprice
    let I := {a : Finset E × Finset E //
      EvenState g a.1 ∧ Connected g (a.1 ∪ a.2) ∧ Connected g (a.1ᶜ ∪ a.2)}
    let L : I → E → ℝ := fun i e => if e ∈ i.val.2 then 1 else 0
    have hload (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
        ∃ i : I, ∑ e, L i e * w e ≤ ∑ e, b e * w e := by
      obtain ⟨s, h, hs, hc1, hc2, hle⟩ := hprice w hw
      refine ⟨⟨(s, h), hs, hc1, hc2⟩, ?_⟩
      simpa only [L, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
        univ_inter] using hle
    obtain ⟨p, hp, hp1, hL⟩ := load_distribution L hload
    let T : I × Bool → Finset E := fun a => if a.2 then a.1.val.1ᶜ else a.1.val.1
    let F : Unit → I × Bool → Finset E := fun _ a =>
      if a.2 then a.1.val.2 ∩ a.1.val.1 else a.1.val.2 \ a.1.val.1
    refine ⟨I, inferInstance, p, T, hp, hp1, ?_, fun _ => rfl, ?_⟩
    · rintro ⟨i, b'⟩
      cases b'
      · exact i.property.1
      · intro f
        have htot := sum_add_sum_compl i.val.1 (fun e => f (g e).1 + f (g e).2)
        rw [i.property.1 f, zero_add] at htot
        exact htot.trans (he f)
    · refine partition_necessary (J := Unit) (fun a => hp a.1) (fun _ => 1) F
        (fun _ => zero_le_one) (by simp) ?_ ?_
      · rintro _ ⟨i, b'⟩
        cases b'
        · have heq : i.val.1 ∪ (i.val.2 \ i.val.1) = i.val.1 ∪ i.val.2 := by
            ext e
            simp
          simpa only [T, F, Bool.false_eq_true, ↓reduceIte, heq] using i.property.2.1
        · have heq : i.val.1ᶜ ∪ (i.val.2 ∩ i.val.1) = i.val.1ᶜ ∪ i.val.2 := by
            ext e
            simp
            tauto
          simpa only [T, F, ↓reduceIte, heq] using i.property.2.2
      · intro e
        simp only [Fintype.sum_unique, one_mul, Use, Fintype.sum_prod_type, Fintype.sum_bool]
        refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hL e)
        by_cases h1 : e ∈ i.val.1 <;> by_cases h2 : e ∈ i.val.2 <;> simp [F, L, h1, h2]
  · rintro ⟨I, _, p, T, hp, hp1, hTe, hTc, hpb⟩ w hw
    obtain ⟨F, hF, hcost⟩ := joint_fee (fun _ : I × Bool => hall) (fun a : I × Bool => hp a.1) hpb w hw
    have hne : (univ : Finset I).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hp1
      exact zero_ne_one hp1
    let c : I → ℝ := fun i => (∑ e ∈ F (i, false), w e) + ∑ e ∈ F (i, true), w e
    obtain ⟨i, _, hi⟩ := exists_min_image univ c hne
    refine ⟨T (i, false), F (i, false) ∪ F (i, true), hTe (i, false),
      connected_mono (hF (i, false)) (union_subset_union_right subset_union_left),
      connected_mono (hTc i ▸ hF (i, true)) (union_subset_union_right subset_union_right), ?_⟩
    have hunion : (∑ e ∈ F (i, false) ∪ F (i, true), w e) ≤ c i := by
      have hsi := sum_union_inter (s₁ := F (i, false)) (s₂ := F (i, true)) (f := w)
      have hinter : 0 ≤ ∑ e ∈ F (i, false) ∩ F (i, true), w e :=
        sum_nonneg fun e _ => hw e
      dsimp only [c]
      linarith
    have hmean : c i ≤ ∑ a : I × Bool, p a.1 * ∑ e ∈ F a, w e := by
      calc
        c i = ∑ j, p j * c i := by rw [← sum_mul, hp1, one_mul]
        _ ≤ ∑ j, p j * c j :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hp j)
        _ = ∑ a : I × Bool, p a.1 * ∑ e ∈ F a, w e := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_bool]
          dsimp only [c]
          ring
    exact hunion.trans (hmean.trans hcost)

#print axioms complementary_price_iff

end
end RailBridge
