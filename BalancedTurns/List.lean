import BalancedTurns.Fixed
import TurnJoins.Law

/-!
# One extra comparison in a fixed coloring

The list gives the same count for two edges of different colors as
it does for incident edges. The edges can be far apart. From six
paid edges the reserve covers two edges and 520 more uses in 1200.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

private theorem fixed_comparison (hg : Quartic g) (hk : k a ≠ k b) (X : Finset E) :
    let f (S : Finset E) := (jump (decide (a ∈ S)) (decide (b ∈ S)) : ℝ)
    1/5 * (∑ A, cycleWeight g A * f A) + 1/10 * f X +
      7/10 * (∑ i : Duo, (1/6) * f (factor k i)) = (680 + 120 * f X) / 1200 := by
  intro f
  obtain ⟨q,hq,ha,hb,_⟩ := incidence_flow hg.cuts (show a ≠ b from fun e => hk (congrArg k e))
  let Y := color (fun e => decide (q e = 1)) true
  have he : EvenState g Y := hq.even (CycleMidpoint.quartic_even hg) true
  have hu : 2 * (∑ x ∈ allCycles g, f (selected x)) = ((allCycles g).card : ℝ) := by
    unfold f
    exact_mod_cast even_half (a := a) (b := b) he (by simp [Y,color,ha]) (by simp [Y,color,hb])
  have hc : (∑ i : Duo, f (factor k i)) = 4 := by
    unfold f
    exact_mod_cast four_choices k hk
  rw [sum_cycleWeight_mul,← mul_sum,hc]
  have h : (∑ x ∈ allCycles g, f (selected x)) / ((allCycles g).card : ℝ) = 1/2 := by
    exact (div_eq_iff (by exact_mod_cast (card_allCycles_pos g).ne')).mpr (by linarith)
  rw [h]
  ring

theorem fixed_list [Nonempty V] (hg : Quartic g) (hw : Ten.CutBound g)
    (hk : Proper g k) (hG : Girth g 6) (hX : Two g X)
    (hc : ∀ (i : Duo) (A : Finset V), A.Nonempty → Closed g (factor k i) A → 8 ≤ A.card) :
    let m := (allCycles g).card * 6
    ∃ (J : Type) (_ : Fintype J) (x : J → E → Bool), TurnList g X m x ∧
      (∀ a b, k a ≠ k b →
        ∑ j, jump (x j a) (x j b) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m) ∧
      ∀ P : Finset E, 6 ≤ P.card →
        (∑ j, pairCost g (x j) P) + 918*m ≤ 199*m*P.card := by
  intro m
  have hl := hG.loopless (by decide)
  letI : Nonempty Duo := Fintype.card_pos_iff.mp (by rw [duo_card]; decide)
  obtain ⟨J,_,S,hJ,he,ht⟩ := mixed_sample hX (factor_two hl hk)
  let x (j : J) (e : E) := decide (e ∈ S j)
  have hm : 0 < m := Nat.mul_pos (card_allCycles_pos g) (by decide)
  rw [duo_card] at hJ
  simp only [duo_card,Nat.cast_ofNat,← one_div] at ht
  have hd (a b) (hab : k a ≠ k b) :
      ∑ j, jump (x j a) (x j b) = (680 + 120 * jump (decide (a ∈ X)) (decide (b ∈ X))) * m := by
    have h := ht (fun A => (jump (decide (a ∈ A)) (decide (b ∈ A)) : ℝ))
    have hh := fixed_comparison hg hab X
    dsimp only at hh
    rw [hh] at h
    apply Nat.cast_injective (R := ℝ)
    unfold x m
    push_cast
    rw [h]
    ring
  refine ⟨J,inferInstance,x,⟨hm,hJ,fun j => membership_parity (he j),?_⟩,hd,?_⟩
  · exact fun v a ha b hb hn => hd a b fun hh => hn (colors_inj hk v ha hb hh)
  intro P hp
  have hu : univ \ Pᶜ = P := by ext; simp
  have hs (R) (hr : R ∈ (clusters g Pᶜ univ).parts) (hh : (univ \ R).card < 4) :
      ∑ i : Duo, (1/6) * pairExcess g Pᶜ (factor k i) = 0 := by
    simp only [fun i => covers_pair hg hG (factor_two hl hk i) hr (by omega),
      mul_zero,sum_const_zero]
  have hn : (6:ℝ) ≤ P.card := by exact_mod_cast hp
  have hr := reserve_of_charge hg hw hG hX (by rw [hu]; omega) hs
    (fixed_price hg hk hl hw hc Pᶜ) (r := 918/1200) le_rfl (by rw [hu]; linarith)
  rw [hu] at hr
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold x m
  rw [Nat.cast_add,Nat.cast_sum]
  simp_rw [pairCost_eq (connected_of_four_cuts hg.cuts)]
  rw [ht,complementary_mean (CycleMidpoint.quartic_even hg)]
  push_cast
  have h := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 1200 * (((allCycles g).card : ℝ) * 6)
    by positivity)
  linarith only [h]

#print axioms fixed_list


end
end RailBridge.FactorSwap
