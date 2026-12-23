import ManyPairs.RateTours

/-!
# Mean prices and vertex charges for one list of walks
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

theorem tier_price_sum {E : Type} [Fintype E] [DecidableEq E]
    {q : ℕ} {X : Fin (3 * q) → Finset E} {A R : Finset E}
    (hr : R ⊆ A)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 2 else 1))
    (w : E → ℝ) :
    (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e)) =
      (q : ℝ) * ((∑ e, w e) + ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e)) := by
  have hdis : Disjoint R Aᶜ := by
    refine disjoint_left.mpr ?_
    intro e heR heA
    exact mem_compl.mp heA (hr heR)
  have hs := search_price (D := Aᶜ) hdis w (fun e _ => by
    simpa [mem_compl] using hf e)
  calc
    _ = (q : ℝ) *
        (2 * (∑ e, w e) + 2 * (∑ e ∈ R, w e) - ∑ e ∈ Aᶜ, w e) := hs
    _ = _ := by
      rw [← sum_add_sum_compl A w]
      ring

theorem paid_of_tier_rows {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {g : E → V × V}
    {q : ℕ} {X : Fin (3 * q) → Finset E} {A R : Finset E}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hq : 0 < q) (hr : R ⊆ A)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 2 else 1))
    (he : ∀ i, EvenState g (X i))
    (hc : ∀ i, Connected g (X i ∪ R))
    (hp : ∀ v, (∑ i, portCharge (X i ∩ star g v).card) ≤ 3 * q)
    (w : E → ℝ) :
    PaidWalks g w
      ((∑ e, w e) - ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e)) := by
  intro p hn
  letI : Nonempty (Fin (3 * q)) := ⟨⟨0,by omega⟩⟩
  have hrows := tier_price_sum hr hf w
  have hports :
      (∑ i, ∑ v, p v * (portCharge (X i ∩ star g v).card : ℝ)) ≤
        ∑ _i : Fin (3 * q), ∑ v, p v := by
    rw [sum_comm]
    calc
      _ ≤ ∑ v, p v * (3 * q : ℕ) := by
        apply sum_le_sum
        intro v _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hn v)
        exact_mod_cast hp v
      _ = ∑ _i : Fin (3 * q), ∑ v, p v := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul]
        norm_num [Nat.cast_mul]
        ring
  have hcost :
      (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
        ((∑ e, w e) - ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e)))) =
        ∑ _i : Fin (3 * q), 2 * (∑ e, w e) := by
    rw [sum_add_distrib,← mul_sum,hrows,sum_const,sum_const,card_univ,
      Fintype.card_fin]
    simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have havg :
      (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
        ((∑ e, w e) - ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e)) +
        ∑ v, p v * (portCharge (X i ∩ star g v).card : ℝ))) ≤
      ∑ _i : Fin (3 * q), (2 * (∑ e, w e) + ∑ v, p v) := by
    calc
      _ = (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
          ((∑ e, w e) - ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e)))) +
          ∑ i, ∑ v, p v * (portCharge (X i ∩ star g v).card : ℝ) :=
        sum_add_distrib
      _ ≤ (∑ _i : Fin (3 * q), 2 * (∑ e, w e)) +
          ∑ _i : Fin (3 * q), ∑ v, p v := add_le_add hcost.le hports
      _ = _ := sum_add_distrib.symm
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨X i,R \ X i,fun e _ => hl e,he i,?_,hi⟩
  simpa only [union_sdiff_self_eq_union] using hc i

#print axioms tier_price_sum
#print axioms paid_of_tier_rows

end
end RailBridge.Paired
