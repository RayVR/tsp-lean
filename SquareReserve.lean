import SquareParityMix

/-!
# Four thirds from the light weight of each cut

Each square can have a different weight from zero to three eighths.
For `n` circles a minimum cut weight of `(5 - 4/n)/4` suffices.
-/

namespace FundamentalMatch

open Finset FractionalCuts TSPRealTours

/-- Give each connection the same weight. The rest pays for parity. -/
theorem two_budgets {I F : Type} [Fintype I] (p : I → F × F)
    (a u : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 3/8) (hp : ∀ i, 0 ≤ u i)
    (d : ℝ) (hd2 : d ≤ 2)
    (hl : ∀ i, u i ≤ (4 - 2 * d) * (4 * a i))
    (hh : ∀ i, 2 * (4 * a i + u i) ≤ 5 - 2 * d)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      5 - 2 * d ≤ ∑ i, if g (p i).1 ≠ g (p i).2 then 4 * a i + u i else 0) :
    ∃ z t : I → ℝ,
      (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ 1) ∧ (∀ i, 0 ≤ t i) ∧ (∀ i, t i ≤ 1/2) ∧
      (∀ i, 2 * z i + t i = 4 * a i) ∧
      (∀ g : F → Bool, (∃ i j, g i ≠ g j) →
        2 - d ≤ ∑ i, if g (p i).1 ≠ g (p i).2 then z i + u i / 2 else 0) ∧
      (∀ g : F → Bool, (∃ i j, g i ≠ g j) →
        1 ≤ ∑ i, if g (p i).1 ≠ g (p i).2 then t i else 0) := by
  have h5 : 0 < 5 - 2 * d := by linarith
  let t : I → ℝ := fun i => (4 * a i + u i) / (5 - 2 * d)
  let z : I → ℝ := fun i => (4 * a i - t i) / 2
  have ht0 (i : I) : 0 ≤ t i := div_nonneg (by linarith [ha i, hp i]) h5.le
  have ht1 (i : I) : t i ≤ 1 / 2 := by
    rw [div_le_iff₀ h5]
    linarith [hh i]
  have hz0 (i : I) : 0 ≤ z i := by
    have ht_le : t i ≤ 4 * a i := by
      rw [div_le_iff₀ h5]
      linarith [hl i]
    dsimp only [z]
    linarith
  have hz1 (i : I) : z i ≤ 1 := by
    have h4 : 4 * a i ≤ 3 / 2 := by linarith [hu i]
    have hti : 0 ≤ t i := ht0 i
    dsimp only [z]
    linarith
  have hsum (i : I) : 2 * z i + t i = 4 * a i := by
    dsimp only [z]
    ring
  have hident (i : I) : z i + u i / 2 = (2 - d) * t i := by
    dsimp only [z, t]
    have h5ne : 5 - 2 * d ≠ 0 := h5.ne'
    field_simp [h5ne]
    ring
  have htcut (g : F → Bool) (hg : ∃ i j, g i ≠ g j) :
      1 ≤ ∑ i, if g (p i).1 ≠ g (p i).2 then t i else 0 := by
    have h := hcut g hg
    rw [← sum_filter] at h ⊢
    have heq : (∑ i ∈ univ.filter (fun i => g (p i).1 ≠ g (p i).2), t i) =
        (∑ i ∈ univ.filter (fun i => g (p i).1 ≠ g (p i).2), (4 * a i + u i)) / (5 - 2 * d) := by
      rw [sum_div]
    rw [heq, le_div_iff₀ h5]
    linarith
  have hzcut (g : F → Bool) (hg : ∃ i j, g i ≠ g j) :
      2 - d ≤ ∑ i, if g (p i).1 ≠ g (p i).2 then z i + u i / 2 else 0 := by
    have h := htcut g hg
    rw [← sum_filter] at h ⊢
    have heq : (∑ i ∈ univ.filter (fun i => g (p i).1 ≠ g (p i).2), (z i + u i / 2)) =
        (2 - d) * ∑ i ∈ univ.filter (fun i => g (p i).1 ≠ g (p i).2), t i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => hident i
    rw [heq]
    have h2d : 0 ≤ 2 - d := by linarith
    calc
      2 - d = (2 - d) * 1 := by ring
      _ ≤ (2 - d) * ∑ i ∈ univ.filter (fun i => g (p i).1 ≠ g (p i).2), t i :=
        mul_le_mul_of_nonneg_left h h2d
  exact ⟨z, t, hz0, hz1, ht0, ht1, hsum, hzcut, htcut⟩

#print axioms two_budgets

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hMi : Internal pi M) (hHi : Internal pi H) (he : ∀ p, pi (L p) ≠ pi p)
    (hc : FiberConnected pi M H) (hcomm : Function.Commute H L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))

include hs hM hH hL hMi hHi he hc hcomm hv hw

/-- Split the discount between the two connections.
A uniform discount can use part of the same budget. -/
theorem square_discount_tour (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 3/8)
    (u : I → ℝ) (hp : ∀ i, 0 ≤ u i) (d : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hbudget : d * Fintype.card F + ∑ i, u i ≤ 2)
    (hlocal : ∀ i, u i ≤ (4 - 2 * d) * (4 * a i))
    (hlimit : ∀ i, 2 * (4 * a i + u i) ≤ 5 - 2 * d)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      5 - 2 * d ≤ ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2
        then 4 * a i + u i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  obtain ⟨z,t,hz,hz',ht,ht',heq,hzcut,htcut⟩ :=
    two_budgets (squareEnds v pi) a u ha hu hp d hd2 hlocal hlimit hcut
  refine square_split_bound hs hM hH hL hMi hHi he hc hcomm hv hw a z t hz hz' ht ht'
    (fun i => (heq i).le) hu (fun i => u i / 2)
    (fun i => div_nonneg (hp i) (by norm_num)) d hd ?_ hzcut htcut hn r c cs cz ct
  rw [← sum_div]
  linarith

/-- Use the same fraction of each light weight for the tree. -/
theorem square_reserve_four_thirds (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 3/8)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      (5 - 4 / (Fintype.card F : ℝ)) / 4 ≤
        ∑ i, if g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2 then a i else 0)
    (hn : 3 ≤ Fintype.card W) (r : W)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cz : ∀ p, c p p = 0)
    (ct : ∀ p q u, c p u ≤ c p q + c q u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c (squareTable v M H L a) := by
  letI : Nontrivial F := ⟨pi (L r),pi r,he r⟩
  have hF : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
  let d := 2 / (Fintype.card F : ℝ)
  have hd : d ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine square_discount_tour hs hM hH hL hMi hHi he hc hcomm hv hw a ha hu
    (fun _ => 0) (fun _ => le_rfl) d (by unfold d; positivity) (by linarith) ?_ ?_ ?_ ?_
    hn r c cs cz ct
  · have he : d * Fintype.card F = 2 := div_mul_cancel₀ _ (by linarith)
    simp [he]
  · intro i
    exact mul_nonneg (by linarith) (mul_nonneg (by norm_num) (ha i))
  · intro i
    change 2 * (4 * a i + 0) ≤ 5 - 2 * d
    linarith only [hd, hu i]
  intro g hg
  have h := hcut g hg
  rw [← sum_filter] at h ⊢
  simp_rw [add_zero,← mul_sum]
  unfold d
  simp only [div_eq_mul_inv] at h ⊢
  linarith

#print axioms square_discount_tour
#print axioms square_reserve_four_thirds

end FundamentalMatch
