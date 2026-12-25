import RepairTriangle
import PairSwitch

/-!
# A comparison with a new minimum repair on each change

Use the actual price to connect the two new colors. A change can
have zero cost even if it contains paid edges. The two copies
with different colors on the comparison can use the same row.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {G : E → W × W} {u : V} {r : Fin 4 → E} {s : Fin 4}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E}
    {δ l : ℝ} {Y : E → Bool} {e f : E}

omit [Fintype V] in
/-- Use minimum repairs for each coloring with the specified root masses. -/
theorem TestFloor.alternative_fee {c : (E → Bool) → ℝ} (h : TestFloor g u r s w c δ)
    (hall : Connected G univ) (ha : ∀ D, Connected G D ↔ Away g u D)
    (hp : p ∈ stdSimplex ℝ I) (hy : ∀ i, Parity g (x i))
    (hr : RootMass s p (fun i => cutState (x i ∘ r))) :
    δ + (∑ e, w e) ≤ ∑ i, p i * (c (x i) + 6 * ∑ a, fee G w (color (x i) a)) := by
  choose F hF hc using fun i => repair_over hall h.nonneg ∅ (x i)
  simp only [sum_empty,zero_add,empty_union] at hc
  have hu := h.alternative hp hy hr (fun i a => (ha _).mp (hF i a))
  have hnew := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hc i) (hp.1 i)
  simp only [mul_add,mul_left_comm (p _) (6:ℝ),sum_add_distrib,← mul_sum]
  linarith only [hu,hnew]

/-- Each row can use a different change. Use the original row, the new row,
and the version with different colors at the comparison. Keep all signs
of the state prices and the full cost of the initial minimum repairs. -/
theorem TestFloor.switch_distance
    (h : TestFloor g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y e) (y f))) δ)
    (hall : Connected G univ) (ha : ∀ D, Connected G D ↔ Away g u D)
    (hp : p ∈ stdSimplex ℝ I) (hx : ∀ i, Parity g (x i))
    (hm : RootMass s p (fun i => cutState (x i ∘ r))) (P : PairCharges g u C)
    (Y : I → E → Bool) (hY : ∀ i, Parity g (Y i))
    (hr : ∀ i j, Y i (r j) = false) (hef : ∀ i, Y i e ≠ Y i f) :
    let R (y : E → Bool) := ∑ a, fee G w (color y a)
    let y (i : I) (d : E) := x i d ^^ Y i d
    let z (i : I) := if x i e = x i f then y i else x i
    δ + (∑ e, w e) ≤ ∑ i, p i * (P.retained (Y i) (x i) + P.changed (Y i) (z i) +
      6 * R (x i) + (4 - 2 * diff (x i e) (x i f)) * (R (y i) - R (x i))) := by
  intro R y z
  let c (d : E → Bool) := (∑ v, C v d) + l * (2 - 3 * diff (d e) (d f))
  have hy (i) : Parity g (y i) := (hx i).xor (hY i)
  have ho (i) : y i ∘ r = x i ∘ r := by funext j; simp [y,hr]
  have hz (i) : z i = x i ∨ z i = y i := by unfold z; split <;> simp
  have he (i) : z i e ≠ z i f := by
    by_cases hi : x i e = x i f
    · simpa [z,hi,y] using hef i
    simp [z,hi]
  have hz' (i) : z i ∘ r = x i ∘ r := (hz i).elim (fun h => by rw [h]) (fun h => by rw [h,ho])
  have h₀ := h.alternative_fee hall ha hp hx hm
  have h₁ := h.alternative_fee hall ha hp hy (by simp only [ho]; exact hm)
  have h₂ := h.alternative_fee hall ha hp (x := z) (fun i => (hz i).elim
    (fun h => h.symm ▸ hx i) (fun h => h.symm ▸ hy i)) (by simp only [hz']; exact hm)
  have hrow (i) : (c (x i) + 6 * R (x i)) + (c (y i) + 6 * R (y i)) +
      (c (z i) + 6 * R (z i)) = 3 * (P.retained (Y i) (x i) + P.changed (Y i) (z i) +
        6 * R (x i) + (4 - 2 * diff (x i e) (x i f)) * (R (y i) - R (x i))) := by
    have hb := PairCharges.three_bits (Y := Y i) (y := x i) (hz i) e f l
    have ht := P.three_prices (hY i) (hx i) (hz i)
    simp only [if_neg (hef i),if_neg (he i),add_zero,mul_zero] at hb
    have hs : c (x i) + c (y i) + c (z i) =
        3 * (P.retained (Y i) (x i) + P.changed (Y i) (z i)) := by
      unfold c y
      linarith only [hb,ht]
    by_cases hi : x i e = x i f
    · rw [show z i = y i by simp [z,hi]] at hs ⊢
      simp only [diff,if_pos hi]
      linarith only [hs]
    rw [show z i = x i by simp [z,hi]] at hs ⊢
    simp only [diff,if_neg hi]
    linarith only [hs]
  have hu := sum_congr (s₁ := univ) rfl fun i _ => congrArg (p i * ·) (hrow i)
  simp only [mul_left_comm (p _) (3:ℝ),← mul_sum] at hu
  simp only [c,R,mul_add,sum_add_distrib] at h₀ h₁ h₂ hu ⊢
  linarith only [h₀,h₁,h₂,hu]

/-- The price of a change is the tree price less the sum of the
two connection prices of the change. The initial row can reduce
the bound further if its repair costs more than that of the change. -/
theorem TestFloor.switch_limit
    (h : TestFloor g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y e) (y f))) δ)
    (hall : Connected G univ) (ha : ∀ D, Connected G D ↔ Away g u D)
    (b : AffordableTest g u r s p x H) (P : PairCharges g u C)
    (hY : Parity g Y) (hr : ∀ j, Y (r j) = false) (hef : Y e ≠ Y f)
    (hc : (∑ i, p i * P.retained Y (x i)) ≤ 0) :
    let R (y : E → Bool) := ∑ a, fee G w (color y a)
    let z (i : I) := if x i e = x i f then (fun d => x i d ^^ Y d) else x i
    δ + (∑ i, p i * ((8 - 4 * diff (x i e) (x i f)) * max 0 (R (x i) - R Y))) ≤
      (4 - 2 * sep p x e f) * (fee G w ∅ - R Y) + ∑ i, p i * P.changed Y (z i) := by
  intro R z
  let y (i : I) (d : E) := x i d ^^ Y d
  have hd := h.switch_distance hall ha b.mass b.even b.root P (fun _ => Y)
    (fun _ => hY) (fun _ => hr) (fun _ => hef)
  have hold := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (free_repair_le hall (fun a => (ha _).mpr (b.away i a)) ∅ w) (b.mass.1 i)
  simp only [union_empty,sdiff_empty] at hold
  have hh : δ ≤ ∑ i, p i * (P.changed Y (z i) +
      (4 - 2 * diff (x i e) (x i f)) * (R (y i) - R (x i))) := by
    dsimp only at hd
    simp only [mul_add,mul_left_comm (p _) (6:ℝ),sum_add_distrib,← mul_sum] at hd ⊢
    unfold R y z
    linarith only [hd,hc,b.price h.nonneg,hold]
  refine (add_le_add hh (le_refl _)).trans ?_
  have hdist (i) : R (y i) + |R (x i) - R Y| ≤ fee G w ∅ := by
    simpa only [R,y,union_empty] using repair_distance hall h.nonneg ∅ (x i) Y
  have hs : (4 - 2 * sep p x e f) * (fee G w ∅ - R Y) =
      ∑ i, p i * ((4 - 2 * diff (x i e) (x i f)) * (fee G w ∅ - R Y)) := by
    unfold sep rate
    simp only [← mul_assoc,mul_sub,mul_left_comm (p _) (2:ℝ),sum_sub_distrib,← sum_mul,
      ← mul_sum,b.mass.2,one_mul]
    simp only [mul_assoc,← mul_sum]
  rw [hs,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (b.mass.1 i)
  have hpos : 0 ≤ 4 - 2 * diff (x i e) (x i f) := by unfold diff; split <;> norm_num
  have he : R (y i) - R (x i) + 2 * max 0 (R (x i) - R Y) ≤ fee G w ∅ - R Y := by
    rcases le_total (R (x i)) (R Y) with hi|hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      linarith only [hdist i,neg_le_abs (R (x i) - R Y)]
    rw [max_eq_right (sub_nonneg.mpr hi)]
    linarith only [hdist i,le_abs_self (R (x i) - R Y)]
  change P.changed Y (z i) + _ * (R (y i) - R (x i)) + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left he hpos]

/-- This bound needs only the change itself. There is no prescribed
path through the graph. -/
theorem TestFloor.switch_tree
    (h : TestFloor g u r s w (fun y => (∑ v, C v y) + l * (2 - 3 * diff (y e) (y f))) δ)
    (hall : Connected G univ) (ha : ∀ D, Connected G D ↔ Away g u D)
    (P : PairCharges g u C) (hp : RootedPrices g u) (hg : Quartic g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hY : Parity g Y) (ho : ∀ j, Y (r j) = false) (hef : Y e ≠ Y f)
    (hm : ∀ v, ∃ m : Fin 3, ∀ j, j ≠ m → Y (P.d v 0) = Y (P.d v j.succ) → P.a v j ≤ 0) :
    δ ≤ 4 * (fee G w ∅ - ∑ a, fee G w (color Y a)) +
      ∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then 0 else max 0 (P.a v j) := by
  obtain ⟨J,hJ,q,y,F,b,hc,_⟩ := P.affordable hp hg hr hi s hm
  have hb := h.switch_limit hall ha b P hY ho hef hc
  dsimp only at hb
  have hcost : 0 ≤ fee G w ∅ - ∑ a, fee G w (color Y a) := by
    have hu := repair_distance hall h.nonneg ∅ (fun _ => false) Y
    have he := (le_add_of_nonneg_right (abs_nonneg _)).trans hu
    simpa only [Bool.false_xor,union_empty] using sub_nonneg.mpr he
  refine le_trans (le_add_of_nonneg_right ?_) (hb.trans (add_le_add ?_ ?_))
  · refine sum_nonneg fun j _ => mul_nonneg (b.mass.1 _) (mul_nonneg ?_ (le_max_left _ _))
    unfold diff
    split <;> norm_num
  · apply mul_le_mul_of_nonneg_right (sub_le_self _ _) hcost
    exact mul_nonneg (by norm_num) (sum_nonneg fun j _ =>
      mul_nonneg (b.mass.1 j) (by unfold diff; split <;> norm_num))
  rw [← one_mul (∑ v, ∑ j : Fin 3, if Y (P.d v 0) = Y (P.d v j.succ) then (0 : ℝ) else max 0 (P.a v j)),← b.mass.2,sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (b.mass.1 _)
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  split_ifs <;> first | exact le_max_right _ _ | exact le_max_left _ _

#print axioms TestFloor.alternative_fee
#print axioms TestFloor.switch_distance
#print axioms TestFloor.switch_limit
#print axioms TestFloor.switch_tree

end
end RailBridge.Paired
