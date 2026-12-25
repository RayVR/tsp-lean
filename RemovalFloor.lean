import OrdinaryLaw
import ForkTests

/-!
# The cost bound after each vertex removal

Keep the edge prices of the original graph. Do not normalize the remaining
prices. The charge on the new pair can have either sign. A row can claim
a refund up to its own threshold for connection.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {v : V} {p : Fin 4 → E} {a : Fin 4 → Rest v}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {Z : Fin 4 → ℝ} {δ : ℝ} {u : Rest v}

variable (h : Arms g v p a) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hu : ∀ i, a i = u → i = 0)
    (hb : TestFloor g u.val r s w (fun y => ∑ t, C t y) δ)
    (hz : ∀ y, Even (∑ e ∈ star g v, (y e).toNat) → C v y = Z (cutState (y ∘ p)))
include h hl hu hb hz

/-- Each smaller triple must pay the original gap and the spare price
less the mean cost of restoration. The refund can vary with the row. -/
theorem Arms.removal_floor (R : (Smaller g v → Bool) → ℝ)
    (hR : ∀ y, R y ≠ 0 → y (.inl false) = y (.inl true) ∧
      ¬ LinkedBelow (smooth g a) u (a 1) (a 2) y (y (.inl false)) (jointCost g a u w p) (R y)) :
    let μ := leastArm a u (w ∘ p)
    let l := (Z 0 + 6 * μ - Z 1) / 3
    TestFloor (smooth g a) u (collapse g v p ∘ r) s (jointCost g a u w p)
      (fun y => (∑ t, carry g v p C t y) +
        l * (2 - 3 * diff (y (.inl false)) (y (.inl true))) - 6 * R y)
      (δ + spare a u (w ∘ p) - (Z 0 + 6 * μ + 2 * Z 1) / 3) := by
  intro μ l
  refine ⟨joint_nonneg a u p hb.nonneg,?_⟩
  rintro j y H ⟨ha,hp,hc,hs⟩
  let W := jointCost g a u w p
  let Δ := spare a u (w ∘ p) - (Z 0 + 6 * μ + 2 * Z 1) / 3
  let x (k : Fin 3) := y k ∘ collapse g v p
  have hx k : Parity g (x k) := h.parity hl (hp k)
  have step (k : Fin 3) : ∃ K : Finset E, (∀ b, Away g u.val (color (x k) b ∪ K)) ∧
      rowExcess w C (x k) K + Δ ≤ rowExcess W (carry g v p C) (y k) (H k) +
        l * (2 - 3 * diff (y k (.inl false)) (y k (.inl true))) - 6 * R (y k) := by
    obtain ⟨A,hA,hpay⟩ := h.jointRow hl u hu (hc k) w hb.nonneg
    obtain ⟨K,hK,hcost⟩ : ∃ K : Finset E, (∀ b, Away g u.val (color (x k) b ∪ K)) ∧
        (∑ d ∈ K, w d) + R (y k) ≤ ∑ d ∈ reopen p (H k) A, w d := by
      by_cases hzero : R (y k) = 0
      · exact ⟨_,hA,by rw [hzero,add_zero]⟩
      exact h.refund u hu (hc k) hA w _ (hR _ hzero).1 (hR _ hzero).2
    refine ⟨K,hK,?_⟩
    have hsum : ∑ t, C t (x k) = (∑ t, carry g v p C t (y k)) + C v (x k) :=
      RailBridge.Paired.rest_sum v _
    have hv := hz (x k) (hx k v)
    rw [show cutState (x k ∘ p) = _ from h.state (y k)] at hv
    unfold rowExcess
    rw [hsum,hv]
    dsimp only [W,Δ,l,μ,diff]
    split_ifs at hpay ⊢ <;> linarith only [hpay,hcost]
  choose K hK hk using step
  have hbig := hb.lower j x K ⟨ha,hx,hK,hs⟩
  have hsum := sum_le_sum (s := univ) fun k _ => hk k
  simp only [rowExcess,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,W,Δ] at hsum hbig ⊢
  linarith only [hsum,hbig]

#print axioms Arms.removal_floor

open scoped Classical in
/-- If the distribution meets the edge budget, the gap must come
from the other star charges or from agreements with a connection. -/
theorem Arms.connected_loss {q : I → ℝ} {x : I → Smaller g v → Bool}
    {H : I → Finset (Smaller g v)}
    (b : AffordableTest (smooth g a) u (collapse g v p ∘ r) s q x H) :
    let U := Z 0 + 6 * leastArm a u (w ∘ p)
    let M := (∑ i, if SameColorConnected g p a u w ((U - Z 1) / 6) (x i) then q i else 0)
    δ + spare a u (w ∘ p) - Z 1 ≤
      (∑ i, q i * ∑ t, carry g v p C t (x i)) + (U - Z 1) * M := by
  intro U M
  let A := SameColorConnected g p a u w ((U - Z 1) / 6)
  let R (y : Smaller g v → Bool) := if y (.inl false) = y (.inl true) ∧ ¬ A y
    then (U - Z 1) / 6 else 0
  have hR (y) (hy : R y ≠ 0) : y (.inl false) = y (.inl true) ∧
      ¬ LinkedBelow (smooth g a) u (a 1) (a 2) y (y (.inl false)) (jointCost g a u w p) (R y) := by
    unfold R at hy ⊢
    split at hy
    · next ha => exact ⟨ha.1,by rw [if_pos ha]; exact fun h => ha.2 ⟨ha.1,h⟩⟩
    exact absurd rfl hy
  have hh := (h.removal_floor hl hu hb hz R hR).charge_gap b
  have hid (i) :
      (U - Z 1) / 3 * (2 - 3 * diff (x i (.inl false)) (x i (.inl true))) -
        6 * R (x i) = (if A (x i) then U - Z 1 else 0) - (U - Z 1) / 3 := by
    by_cases ha : A (x i)
    · simp only [R,ha,ha.1,diff,if_true,not_true_eq_false,and_false,if_false]
      ring
    simp only [R,ha,diff,not_false_eq_true,and_true,if_false]
    split <;> ring
  change δ + _ - (U + 2 * Z 1) / 3 ≤ ∑ i, q i * ((_ + (U - Z 1) / 3 * _) - _) at hh
  simp only [add_sub_assoc,hid] at hh
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    mul_ite,mul_zero,← sum_mul,b.mass.2,one_mul] at hh
  have hM : (∑ i, if A (x i) then q i * (U - Z 1) else 0) = (U - Z 1) * M := by
    rw [mul_comm]
    simp only [M,sum_mul,ite_mul,zero_mul,A]
  simp only [mul_sub] at hM
  linarith only [hh,hM]

#print axioms Arms.connected_loss

end
end RailBridge.Paired
