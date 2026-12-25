import ManyPairs.ParityRates
import FourComplements

/-!
# A heavy even set that meets all cuts of size three

Each edge of a loopless bridgeless graph has frequency two thirds in
a finite list of even sets. Each set in the list meets each cut of size
three in two edges. Select one set by price.
-/

namespace RailBridge.Pairs

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℝ} {A S : Finset E}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem jump_total (g : E → V × V) (f : V → Bool) :
    ∑ e, jump (f (g e).1) (f (g e).2) =
      (univ.filter fun e => f (g e).1 ≠ f (g e).2).card := by
  simp only [card_filter,jump,Ne,ite_not]

private theorem meets_three {q : ℕ} {D : Fin (3*q) → Finset E}
    (he : ∀ i, EvenState g (D i))
    (hc : ∀ e, (∑ i, if e ∈ D i then 1 else 0 : ℕ) = q * 2)
    (i) (f : V → Bool) (hf : ∀ e ∈ D i, f (g e).1 = f (g e).2) :
    (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≠ 3 := by
  let B := univ.filter fun e => f (g e).1 ≠ f (g e).2
  have hb : B = Uniform.border g (univ.filter fun a => f a) := by
    ext e
    simp [B,Uniform.border]
  intro h
  change B.card = 3 at h
  have hle (j) (_ : j ∈ univ) : (B ∩ D j).card ≤ 2 := by
    have h₀ := card_le_card (show B ∩ D j ⊆ B from inter_subset_left)
    have h₁ : Even (B ∩ D j).card := by
      rw [inter_comm,hb]
      exact Uniform.even_inter_border (he j) _
    rw [Nat.even_iff] at h₁
    omega
  have ht (j) : (B ∩ D j).card = ∑ e ∈ B, if e ∈ D j then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter]
  have hi : (B ∩ D i).card = 2 := by
    refine (sum_eq_sum_iff_of_le hle).mp ?_ _ (mem_univ _)
    simp_rw [ht]
    rw [sum_comm]
    simp only [hc,sum_const,h,card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (B ∩ D i).card by omega)
  exact (mem_filter.mp (mem_inter.mp he).1).2 (hf _ (mem_inter.mp he).2)

/-- At most a third of the total price stays outside S. The graph after
contraction of S has no cut of size three. -/
theorem heavy_even (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h2 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      2 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) (w : E → ℝ) :
    ∃ S, EvenState g S ∧ 3 * (∑ e, if e ∈ S then 0 else w e) ≤ ∑ e, w e ∧
      ∀ f : V → Bool, (∀ e ∈ S, f (g e).1 = f (g e).2) →
        (univ.filter fun e => f (g e).1 ≠ f (g e).2).card ≠ 3 := by
  obtain ⟨q,hq,D,he,hc⟩ := Paired.parity_rates hl 3 (by decide) (fun _ => 2)
    (fun _ => by norm_num) (fun f e h => by
      rw [← mul_sum,jump_total]
      exact Nat.mul_le_mul_left 2 (h2 f ⟨_,_,h⟩))
  haveI : Nonempty (Fin (3*q)) := ⟨⟨0,by omega⟩⟩
  have hmiss (e) : (∑ i, if e ∈ D i then 0 else w e) = (q : ℝ) * w e := by
    have hi (i) : (if e ∈ D i then 0 else w e) = (1 - ((if e ∈ D i then 1 else 0 : ℕ) : ℝ)) * w e := by
      split <;> simp
    simp only [hi,← sum_mul,sum_sub_distrib,← Nat.cast_sum,hc,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hh : (∑ i, 3 * ∑ e, if e ∈ D i then 0 else w e) ≤
      ∑ _i : Fin (3*q), ∑ e, w e := by
    rw [← mul_sum,sum_comm]
    simp only [hmiss,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_assoc _ _ _).symm
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hh
  exact ⟨D i,he i,hi,meets_three he hc i⟩

#print axioms heavy_even

end
end RailBridge.Pairs
