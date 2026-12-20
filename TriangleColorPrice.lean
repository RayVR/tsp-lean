import TriangleRepair
import TriangleDistinct
import FactorCuts

/-!
# Price bound for complementary triangle factors

One parity state and its complement use the same repair set.
This set connects the two factors and obeys the price bound.
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

theorem triangle_color_price
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hk : 0 < k) (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (w : I × Bool → ℝ) (hw : ∀ e, 0 ≤ w e) (u : I → ℝ) :
    ∃ (B : Finset I) (S H : Finset (I × Bool)),
      (∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ B then 0 else 1) ∧
      Connected (edge R) (S ∪ H) ∧ Connected (edge R) (Sᶜ ∪ H) ∧
      (∑ e ∈ H, w e) + (∑ i ∈ B, u i) ≤ (∑ e, w e) / 6 + (∑ i, u i) / 3 := by
  let S : Fin (3*k) × (I → Bool) → Finset (I × Bool) :=
    fun x => univ.filter fun p => oddBit R (D x.1) x.2 p = true
  let flip : Fin (3*k) × (I → Bool) → Fin (3*k) × (I → Bool) :=
    fun x => (x.1, fun i => !x.2 i)
  have hc : Connected (edge R) univ := by
    intro z hz i j
    by_contra h
    have h4 := four_of_three htri h3 z ⟨i, j, h⟩
    have he : (univ.filter fun p : I × Bool => z p.1 ≠ z (R p).1) = ∅ := by
      ext p
      have hp : z p.1 = z (R p).1 := hz p (mem_univ p)
      simp [hp]
    rw [he, card_empty] at h4
    omega
  have hhalf (p : I × Bool) : (∑ x, if p ∈ S x then law x else 0) = 1 / 2 := by
    simpa [S] using balanced_mean hk
      (fun x => oddBit R (D x.1) x.2 p) (fun x => odd_compl _ _ _ _)
  obtain ⟨hnonneg, htotal, hpart⟩ :=
    (parity_repairs_iff (edge R) S law hc hhalf).mpr
      (triangle_repairs htri h3 hk hd hfreq)
  obtain ⟨F, hFconn, hFcost⟩ := joint_fee (fun _ => hc) hnonneg hpart w hw
  have hSflip (x : Fin (3*k) × (I → Bool)) : S (flip x) = (S x)ᶜ := by
    ext p
    simp only [S, flip, mem_compl, mem_filter, mem_univ, true_and, odd_compl]
    cases oddBit R (D x.1) x.2 p <;> simp
  let price : Fin (3*k) × (I → Bool) → ℝ :=
    fun x => (∑ e ∈ F x, w e) + (∑ e ∈ F (flip x), w e) + ∑ i ∈ D x.1, u i
  have hFmean :
      (∑ x, law x * ((∑ e ∈ F x, w e) + ∑ e ∈ F (flip x), w e)) ≤ (∑ e, w e) / 6 := by
    have hp := paired_mean (k := k) (I := I) (fun x => ∑ e ∈ F x, w e)
    change (∑ x, law x * ((∑ e ∈ F x, w e) + ∑ e ∈ F (flip x), w e)) =
      2 * ∑ x, law x * ∑ e ∈ F x, w e at hp
    rw [hp]
    have hsum : (∑ e : I × Bool, (1 / 12 : ℝ) * w e) = (∑ e, w e) / 12 := by
      rw [← mul_sum]
      ring
    linarith [hFcost, hsum]
  have huMean :
      (∑ x : Fin (3*k) × (I → Bool), law x * ∑ i ∈ D x.1, u i) = (∑ i, u i) / 3 := by
    calc
      (∑ x : Fin (3*k) × (I → Bool), law x * ∑ i ∈ D x.1, u i)
          = ∑ x : Fin (3*k) × (I → Bool),
              ∑ i : I, (law x * (if i ∈ D x.1 then (1 : ℝ) else 0)) * u i := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum, ← univ_inter (D x.1), ← filter_mem_eq_inter, sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ D x.1 <;> simp [hi]
      _ = ∑ i : I, (∑ x : Fin (3*k) × (I → Bool),
              law x * (if i ∈ D x.1 then (1 : ℝ) else 0)) * u i := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => by rw [sum_mul]
      _ = ∑ i : I, (1 / 3 : ℝ) * u i := by
        refine sum_congr rfl fun i _ => by rw [mark_mass hk hfreq i]
      _ = (∑ i, u i) / 3 := by
        rw [← mul_sum]
        ring
  have hmean : (∑ x, law x * price x) ≤ (∑ e, w e) / 6 + (∑ i, u i) / 3 := by
    have hsplit : (∑ x, law x * price x) =
        (∑ x, law x * ((∑ e ∈ F x, w e) + ∑ e ∈ F (flip x), w e)) +
        (∑ x : Fin (3*k) × (I → Bool), law x * ∑ i ∈ D x.1, u i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [price]
      ring
    linarith
  have hne : (univ : Finset (Fin (3*k) × (I → Bool))).Nonempty :=
    ⟨(⟨0, by omega⟩, fun _ => false), mem_univ _⟩
  obtain ⟨x, _, hmin⟩ := exists_min_image univ price hne
  have hprice : price x ≤ (∑ e, w e) / 6 + (∑ i, u i) / 3 := by
    calc
      price x = (∑ y, law y) * price x := by rw [htotal, one_mul]
      _ = ∑ y, law y * price x := sum_mul _ _ _
      _ ≤ ∑ y, law y * price y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmin y (mem_univ y)) (hnonneg y)
      _ ≤ (∑ e, w e) / 6 + (∑ i, u i) / 3 := hmean
  refine ⟨D x.1, S x, F x ∪ F (flip x), ?_, ?_, ?_, ?_⟩
  · intro p
    have hsymm : R.symm p = R (R p) := (Equiv.symm_apply_eq R).mpr (htri p).symm
    have hpair := odd_pair htri (hd x.1) x.2 p
    simp only [portDegree, hsymm, S, mem_filter, mem_univ, true_and]
    by_cases hp : p.1 ∈ D x.1
    · have heq : oddBit R (D x.1) x.2 p = oddBit R (D x.1) x.2 (R (R p)) :=
        not_ne_iff.mp (mt hpair.mp (not_not.mpr hp))
      rw [heq, if_pos hp]
      cases oddBit R (D x.1) x.2 (R (R p)) <;> decide
    · have hne' : oddBit R (D x.1) x.2 p ≠ oddBit R (D x.1) x.2 (R (R p)) := hpair.mpr hp
      rw [if_neg hp]
      cases h1 : oddBit R (D x.1) x.2 p <;>
        cases h2 : oddBit R (D x.1) x.2 (R (R p)) <;>
        simp_all
  · exact connected_mono (hFconn x) (union_subset_union_right subset_union_left)
  · rw [← hSflip x]
    exact connected_mono (hFconn (flip x)) (union_subset_union_right subset_union_right)
  · have hunion : (∑ e ∈ F x ∪ F (flip x), w e) ≤
        (∑ e ∈ F x, w e) + ∑ e ∈ F (flip x), w e := by
      have hnonnegInter : 0 ≤ ∑ e ∈ F x ∩ F (flip x), w e :=
        sum_nonneg fun e _ => hw e
      linarith [sum_union_inter (s₁ := F x) (s₂ := F (flip x)) (f := w)]
    dsimp only [price] at hprice
    linarith

#print axioms triangle_color_price

end
end CutParityLaw.Triangles
