import EulerSwitchPrice
import ExactPortQuotas

/-!
# The cheaper color on a single Euler circuit

At a fixed edge price table each subset of labels gives two prices.
Only the smaller price matters. Exact port quotas become uniform
inclusion probabilities for the subset.
-/

namespace RailBridge.Chords

open Finset Subdivision Subdivision.LineCore

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {U : I → I × Bool → ZMod 2}

/-- For the given set of changes, take the cheaper of the two colors
after payment for the minimum completion of each color. -/
noncomputable def cheaper (R : Equiv.Perm (I × Bool)) (U : I → I × Bool → ZMod 2)
    (w : I × Bool → ℝ) (D : Finset I) : ℝ :=
  min (switchCost R U w D 0) (switchCost R U w D 1)

omit [Nonempty I] in
private theorem cheaper_le (R : Equiv.Perm (I × Bool)) (U : I → I × Bool → ZMod 2)
    (w : I × Bool → ℝ) (D : Finset I) (b : ZMod 2) :
    cheaper R U w D ≤ switchCost R U w D b := by
  rcases (show b = 0 ∨ b = 1 by revert b; decide) with rfl|rfl
  · exact min_le_left _ _
  exact min_le_right _ _

theorem port_prices_iff (hR : ∀ p, p.1 ≠ (R p).1) (hr : Single R) (hU : Columns R U) :
    PortPrices R 2 ↔
    ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) → ∀ z : I → ℝ, ∃ D : Finset I,
      cheaper R U w D + (∑ i ∈ D, z i) ≤ 2/3 * ((∑ p, w p) + ∑ i, z i) := by
  constructor
  · intro h w hw z
    obtain ⟨a,he,hc,_,ha⟩ := h w hw z
    obtain ⟨D,b,ht,hb⟩ := switch_lower hR hr hU w hw a he hc
    simp only [ht,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
      sum_ite_mem,univ_inter] at ha
    exact ⟨D,(add_le_add ((cheaper_le R U w D b).trans hb) le_rfl).trans ha⟩
  intro h w hw z
  obtain ⟨D,hD⟩ := h w hw z
  obtain ⟨b,hb⟩ : ∃ b : ZMod 2, switchCost R U w D b = cheaper R U w D := by
    rcases le_total (switchCost R U w D 0) (switchCost R U w D 1) with h|h
    · exact ⟨0,(min_eq_left h).symm⟩
    exact ⟨1,(min_eq_right h).symm⟩
  obtain ⟨a,he,hc,hm,ht,ha⟩ := switch_upper hR hr hU w hw D b
  refine ⟨a,he,hc,hm,?_⟩
  simp only [ht,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
    sum_ite_mem,univ_inter]
  rw [hb] at ha
  exact (add_le_add ha le_rfl).trans hD

/-- At fixed edge prices the list of subsets can depend on those prices.
Every label belongs to exactly two thirds of the subsets. -/
theorem exact_ports_iff_cheaper (hR : ∀ p, p.1 ≠ (R p).1) (hr : Single R)
    (hU : Columns R U) :
    (∃ k, 0 < k ∧ ∃ f : Fin (3*k) → I × Bool → ℕ, SplitRows R 2 f ∧
      ∀ i, portTotal R f i = 2*k) ↔
    ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
      ∃ k, 0 < k ∧ ∃ D : Fin (3*k) → Finset I,
        (∀ i, (univ.filter fun j => i ∈ D j).card = 2*k) ∧
        (∑ j, cheaper R U w (D j)) ≤ 2*k * ∑ p, w p := by
  constructor
  · rintro ⟨k,hk,f,hf,ht⟩ w hw
    choose D b hD hb using fun j => switch_lower hR hr hU w hw (f j) (hf.1 j) (hf.2.2.1 j)
    refine ⟨k,hk,D,fun i => ?_,?_⟩
    · simpa only [portTotal,hD,← card_filter] using ht i
    calc
      _ ≤ ∑ j, ∑ p, (f j p : ℝ) * w p := by
        exact sum_le_sum fun j _ => (cheaper_le R U w (D j) (b j)).trans (hb j)
      _ ≤ _ := by
        rw [sum_comm,mul_sum]
        refine sum_le_sum fun p _ => ?_
        rw [← sum_mul,← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf.2.2.2.2 p) (hw p)
  rw [exact_ports_iff_prices hR,port_prices_iff hR hr hU]
  intro h w hw z
  obtain ⟨k,hk,D,hd,hb⟩ := h w hw
  have hx : (∑ j, ∑ i ∈ D j, z i) = 2*k * ∑ i, z i := by
    calc
      _ = ∑ j, ∑ i, if i ∈ D j then z i else 0 := by simp
      _ = _ := by
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter,sum_const,hd,nsmul_eq_mul]
        push_cast
        rfl
  have hs : (∑ j, (cheaper R U w (D j) + ∑ i ∈ D j, z i)) ≤
      ∑ _j : Fin (3*k), 2/3 * ((∑ p, w p) + ∑ i, z i) := by
    rw [sum_add_distrib,hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith
  haveI : Nonempty (Fin (3*k)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨D j,hj⟩

#print axioms port_prices_iff
#print axioms exact_ports_iff_cheaper

end RailBridge.Chords
