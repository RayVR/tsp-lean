import CycleLift
import SlotCut
import SquareEvenInterval

/-!
# The full weight interval for a cycle distribution

A cycle distribution gives a tour bound at the reciprocal degree.
Each small cut must contain at most two edges from each cycle.
The half-weight theorem gives the bound at one half.
The interpolation theorem gives the bound for all weights in the interval.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw

/-- A cycle distribution gives the four-thirds bound for all light weights from the reciprocal degree to one half. -/
theorem cycle_interval (k : ℕ) (hk : 3 ≤ k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    {R : Type} [Fintype R] (p : R → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (U : R → Finset F) (T : R → Finset I)
    (hT : ∀ s, ∀ i ∈ T s, (squareEnds v pi i).1 ∈ U s ∧ (squareEnds v pi i).2 ∈ U s)
    (htwo : ∀ s, ∀ z ∈ U s, ((T s ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2)
    (hcluster : ∀ s, ∀ f : F → F,
      (∀ e ∈ T s, f (squareEnds v pi e).1 = f (squareEnds v pi e).2) →
      ∀ i ∈ U s, ∀ j ∈ U s, f i = f j)
    (hγ : ∀ i, (∑ s, if i ∈ U s then p s else 0) ≤ 2/3)
    (hbalance : (∑ s, p s * ((U s).card : ℝ)) +
      2 * (∑ s, if U s = ∅ then p s else 0) = (2/3) * Fintype.card F)
    (d : ℕ) (hd : k ≤ d)
    (hcap : ∀ i, (∑ s, if i ∈ T s then p s else 0) ≤ 8 / (3 * (k:ℝ)) - 4 / (3 * (d:ℝ)))
    (hsmall : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card < d →
      ∀ s, ((T s).filter fun i =>
        g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 2)
    (a : ℝ) (ha : 1 / (k:ℝ) ≤ a) (hu : a ≤ 1/2)
    (hn : 3 ≤ Fintype.card W) (r : W) (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q t, c p t ≤ c p q + c q t) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (table M H L a) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hd' : (k : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  refine square_interpolate (b := 1 / k) ha hu r c ?_ ?_
  · let b : I → ℝ := fun i => (4 / 3) * (1 / (k : ℝ)) - (∑ s, if i ∈ T s then p s else 0) / 2
    have hb_low : ∀ i, 2 / (3 * (d : ℝ)) ≤ b i := by
      intro i
      have hci := hcap i
      dsimp only [b]
      have h1 : (4 / 3 : ℝ) * (1 / (k : ℝ)) - (8 / (3 * (k : ℝ)) - 4 / (3 * (d : ℝ))) / 2 =
          2 / (3 * (d : ℝ)) := by
        field_simp
        ring
      linarith
    have hsum : ∑ _i : I, (1 / (k : ℝ)) = (Fintype.card F : ℝ) / 2 := by
      have hs' : 2 * (Fintype.card I : ℝ) = (k : ℝ) * (Fintype.card F : ℝ) := by
        exact_mod_cast hsize
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_eq_div_iff hk0.ne' (by norm_num)]
      linarith
    have hne (A : Finset F) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
        ∃ x y : F, decide (x ∈ A) ≠ decide (y ∈ A) := by
      obtain ⟨x, hx⟩ := hA
      obtain ⟨y, hy⟩ := hAc
      exact ⟨x, y, by simp [hx, mem_compl.mp hy]⟩
    have hsum_cut (A : Finset F) (f : I → ℝ) :
        (∑ i : I, if (squareEnds v pi i).1 ∈ A ↔ (squareEnds v pi i).2 ∈ A then 0 else f i) =
        ∑ i ∈ univ.filter (fun i =>
          decide ((squareEnds v pi i).1 ∈ A) ≠ decide ((squareEnds v pi i).2 ∈ A)), f i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : (squareEnds v pi i).1 ∈ A ↔ (squareEnds v pi i).2 ∈ A <;>
        simp [h, decide_eq_decide]
    refine cycle_lift hs hM hH hL hMi hHi he hc hcomm hv hw
      p hp hp1 U T hT htwo hcluster hγ hbalance (fun _ => 1 / (k : ℝ)) b hsum
      (fun _ => rfl) (fun i => le_trans (by positivity) (hb_low i)) ?_ ?_ r c cs cz ct
    · intro A hA hAc
      let g : F → Bool := fun z => decide (z ∈ A)
      have hg : ∃ x y, g x ≠ g y := hne A hA hAc
      have hcutA : (k : ℝ) ≤ ((univ.filter fun i =>
          g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card : ℝ) := by
        exact_mod_cast hcut g hg
      rw [hsum_cut A (fun _ => 1 / (k : ℝ)), sum_const, nsmul_eq_mul, mul_one_div, one_le_div hk0]
      exact hcutA
    · intro A hA hAc
      by_cases hA2 : A.card < 2
      · exact Or.inr fun s => slot_cut_small (U s) (T s) (hT s) (htwo s) A hA hA2
      · let g : F → Bool := fun z => decide (z ∈ A)
        have hg : ∃ x y, g x ≠ g y := hne A hA hAc
        let S := univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
        by_cases hSd : S.card < d
        · refine Or.inr fun s => ?_
          have hsm := hsmall g hg hSd s
          have hfilt : ((T s).filter fun i =>
              ¬ ((squareEnds v pi i).1 ∈ A ↔ (squareEnds v pi i).2 ∈ A)) =
              ((T s).filter fun i =>
                g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2) := by
            ext i
            simp [g, decide_eq_decide]
          rw [hfilt]
          exact hsm
        · refine Or.inl ⟨by omega, ?_⟩
          have hSd' : (d : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Nat.le_of_not_lt hSd
          rw [hsum_cut A b]
          calc
            (2 / 3 : ℝ) = (d : ℝ) * (2 / (3 * (d : ℝ))) := by field_simp; ring
            _ ≤ (S.card : ℝ) * (2 / (3 * (d : ℝ))) :=
              mul_le_mul_of_nonneg_right hSd' (by positivity)
            _ = ∑ _i ∈ S, (2 / (3 * (d : ℝ))) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ S, b i := sum_le_sum fun i _ => hb_low i
  · have hu' : 2 * ((k : ℝ) - 1) / (k : ℝ)^2 ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
    exact (square_cut_four_thirds hs hM hH hL hMH hML hHL hMi hHi he hc hcomm hv hw
      k hk hcut (fun _ => 1/2) (fun _ => hu') (fun _ => le_rfl) hn r c cs cz ct).2.2

#print axioms cycle_interval

end FundamentalMatch
