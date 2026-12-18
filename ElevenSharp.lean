import RailSharp
import ElevenPaths

/-!
# A sharp mixture for eleven unit paths

Use step one on the first cap and step three on the last cap.
Each full pairing gives a tour mixture. A single metric gives equality.
-/

namespace ElevenRails

open Finset RailMixture FractionalCuts TSPRealTours TourHull

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The specified table belongs to the tour hull for each full pairing. -/
theorem paired_hull
    (r : V) (L : I → List V) (hn : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hall : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
      objective c x = cycleValue r c L (Equiv.addRight 1) (Equiv.addRight 3))
    {T : V → V → V → ℝ} (hT : Paired x T) :
    mix x T (pathBase (p L))⁻¹ ∈ convexHull ℝ (points r) := by
  have hv : 3 ≤ Fintype.card V := (card_ge_rails L hn hd hall hL).trans' (by decide)
  apply mix_of_signed hv r hx hT
  intro c hc m hmin
  have h := eleven_bound c hc r m hmin L hn hd hall hL
  have hj := paired_cycle_jump r L hn hd hall hL (Equiv.addRight 1) (Equiv.addRight 3)
    (by decide) (by decide) (by decide) (by decide) hx hvalue hT c hc
  have hb : pathBase (p L) = 11 + 2 * ∑ i, 1 / (p L i : ℝ) := by
    unfold pathBase
    simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, one_mul, mul_one]
  have hs : pathBase (p L) * m ≤
      (pathBase (p L) - 1) * objective c x + objective c (joined T) := by
    rw [hb, hvalue c hc, hj]
    simp only [cycleValue, cycleJump, Equiv.addRight_symm_apply, H, D, N, P, p]
    simpa only [edge, jump, sub_eq_add_neg, add_assoc] using h
  apply le_of_mul_le_mul_left _ (pathBase_pos L hL)
  apply hs.trans_eq
  rw [mul_add, ← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ (pathBase_pos L hL).ne',
    ← mul_assoc, mul_inv_cancel₀ (pathBase_pos L hL).ne', one_mul]

/-- The LP and tour minima differ by one on a positive metric.
The coefficient is minimal for each pairing. -/
theorem sharp
    (r : V) (L : I → List V) (hn : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hall : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length) :
    ∃ x c : V → V → ℝ, IsLPOptimum c x ∧
      (∀ d : V → V → ℝ, (∀ a b, d a b = d b a) →
        objective d x = cycleValue r d L (Equiv.addRight 1) (Equiv.addRight 3)) ∧
      (∀ a, c a a = 0) ∧ (∀ a b, a ≠ b → 0 < c a b) ∧
      (∀ a b, c a b = c b a) ∧ (∀ a b d, c a d ≤ c a b + c b d) ∧
      objective c x = pathBase (p L) ∧
      (∀ {a : V} {l : List V}, IsTour a l →
        pathBase (p L) + 1 ≤ pathCost c a l a) ∧
      (∃ l, IsTour r l ∧ pathCost c r l r = pathBase (p L) + 1) ∧
      (∃ T, Paired x T ∧ ∀ S ∈ sides V, defect T S ≤ 0) ∧
      ∀ T, Paired x T →
        mix x T (pathBase (p L))⁻¹ ∈ convexHull ℝ (points r) ∧
        ∀ t : ℝ, t < (pathBase (p L))⁻¹ → mix x T t ∉ convexHull ℝ (points r) := by
  let A : Equiv.Perm I := Equiv.addRight 1
  let B : Equiv.Perm I := Equiv.addRight 3
  have hA : ∀ i, A i ≠ i := by decide
  have hB : ∀ i, B i ≠ i := by decide
  obtain ⟨x, hx, hv⟩ := exists_cycle_point r L hn hd hall hL A B hA hB
    (cycle_exit A (by decide +kernel)) (cycle_exit B (by decide +kernel))
  obtain ⟨c, hzero, hpos, hsymm, htri, hlp, hbase, htour⟩ :=
    exists_sharp_metric r L (by decide) (by decide) hn hd hall hL A B hA hB hx hv
  have hp := pathBase_pos L hL
  have hn' : 3 ≤ Fintype.card V := (card_ge_rails L hn hd hall hL).trans' (by decide)
  have hbal := balanced_pairs hx hn'
  refine ⟨x,c,hlp,hv,hzero,hpos,hsymm,htri,hbase,htour,?_,hbal,?_⟩
  · obtain ⟨T, hT, _⟩ := hbal
    have hm := paired_hull r L hn hd hall hL hx hv hT
    obtain ⟨l,hl,hle⟩ := metric_bound_of_mix r hT (inv_nonneg.mpr hp.le) hm c hsymm htri
    rw [hbase, add_mul, one_mul, inv_mul_cancel₀ hp.ne'] at hle
    exact ⟨l,hl,le_antisymm hle (htour hl)⟩
  · intro T hT
    have hm := paired_hull r L hn hd hall hL hx hv hT
    exact ⟨hm, fun _ ht =>
      smaller_factor_not_tour_hull r L hL hT c hsymm htri hbase htour hm ht⟩

#print axioms paired_hull
#print axioms sharp

end

end ElevenRails
