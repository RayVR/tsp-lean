import BypassPrice
import SwitchMean
import TurnSupport

/-!
# The price of two successive turns

At a turn that preserves every positive pair, the two path edges
give an upper bound on the state price. A path with such a turn at
each middle vertex thus gives a bound on the prices of its three edges.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] {g : E → V × V} {u t v : V} {e d f : E} {i j : Rest v}
    {w : E → ℝ} {C : V → (E → Bool) → ℝ} {r : Fin 4 → E} {s : Fin 4}
    {p : I → ℝ} {x : I → E → Bool} {H : I → Finset E} {ρ : ℝ} {Y : E → Bool}

variable (P : PairCharges g u C) (hy : Parity g Y)
    (hm : ∀ k : Fin 3, 0 < P.a v k → Y (P.d v 0) = Y (P.d v k.succ))

include P hy hm

omit [Fintype V] in
theorem PairCharges.preserved :
    C v (fun _ => false) ≤ C v Y := by
  have h0 : Parity g (fun _ => false) := fun _ => by simp
  rw [P.read _ _ h0,P.read _ _ hy]
  refine sum_le_sum fun k _ => ?_
  by_cases he : Y (P.d v 0) = Y (P.d v k.succ)
  · simp [diff,he]
  simp only [diff,if_true,if_neg he]
  linarith only [le_of_not_gt (mt (hm k) he)]

omit [Fintype V] in
theorem PairCharges.turn_bound (hg : Quartic g)
    (ht : color Y true ∩ star g v = {e,d}) (hne : e ≠ d) {z : E → Bool} (hz : Parity g z) :
    C v z ≤ if z e = z d then C v Y else -C v (fun _ => false) / 2 := by
  obtain ⟨b,hb,hb'⟩ := hg.outside_turn ht hne
  obtain ⟨he',he⟩ := mem_inter.mp (show e ∈ color Y true ∩ star g v by simp [ht])
  obtain ⟨hd',hd⟩ := mem_inter.mp (show d ∈ color Y true ∩ star g v by simp [ht])
  have hi {y} (h : Parity g y) : Even (∑ i, ((y ∘ P.d v) i).toNat) := by
    have hh := h v
    rwa [← P.star_eq,sum_image (P.inj _).injOn] at hh
  rw [← P.star_eq] at he hd hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  obtain ⟨c,_,rfl⟩ := mem_image.mp hd
  obtain ⟨l,_,rfl⟩ := mem_image.mp hb
  have hac : a ≠ c := fun h => hne (congrArg (P.d v) h)
  obtain ⟨hs,hs'⟩ := turn_bits (hi hy) (hi hz) hac (k := l)
    (mem_filter.mp he').2 (mem_filter.mp hd').2 hb'
  have heq (k : Fin 3) (hk : Y (P.d v 0) = Y (P.d v k.succ)) :
      z (P.d v a) = z (P.d v c) ↔ z (P.d v 0) = z (P.d v k.succ) := by
    obtain ⟨q,hq⟩ := state_flip (pattern (cutState (Y ∘ P.d v))) (Y ∘ P.d v)
      (pattern_even _) (hi hy) (pattern_state _)
    have hh : pattern (cutState (Y ∘ P.d v)) 0 = pattern (cutState (Y ∘ P.d v)) k.succ := by
      simpa using ((hq 0).trans hk).trans (hq k.succ).symm
    have hke : cutState (Y ∘ P.d v) = k.succ := by
      simp [pattern,hs,Fin.succ_ne_zero] at hh
      exact hh.symm
    rw [hke] at hs'
    exact hs'
  have h0 : Parity g (fun _ => false) := fun _ => by simp
  rw [P.read _ _ hz,P.read _ _ hy,P.read _ _ h0,← sum_neg_distrib,sum_div,← sum_ite_irrel]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : Y (P.d v 0) = Y (P.d v k.succ)
  · simp only [diff,heq k hk,if_true,if_pos hk]
    split <;> linarith
  have ha := le_of_not_gt (mt (hm k) hk)
  simp only [diff,if_neg hk,if_true]
  split_ifs <;> linarith


variable (h : Bypass g t v e d f i j) (hu : u ≠ v) (hu' : u ≠ t)
    {n : ℕ} (ih : AtomicPrices n) (h4 : 4 ≤ Fintype.card V)
    (hn : Fintype.card V ≤ n + 1) (hg : Quartic g) (h6 : SixCuts g)
    (hr : Function.Injective r) (hi : univ.image r = star g u)
    (hc : ∀ a, StarPrice (star g a) (C a)) (h0 : C u = fun _ => 0)
    (ht : color Y true ∩ star g t = {e,d}) (hv : color Y true ∩ star g v = {e,f})
include h hu hu' ih h4 hn hg h6 hr hi hc h0 ht hv

/-- Two turns give a local lower bound on the price decrease when
the positive pairs at these two vertices keep their agreement. -/
theorem Bypass.turn_gap {δ : ℝ} (hf : TestFloor g u r s w (fun y => ∑ a, C a y) δ)
    (hm' : ∀ k : Fin 3, 0 < P.a t k → Y (P.d t 0) = Y (P.d t k.succ)) :
    3 * (δ + min (w d) (w f) - 5 * w e) ≤
      (C t Y - C t (fun _ => false)) + (C v Y - C v (fun _ => false)) := by
  have hb := h.price_gap (u := ⟨u,hu⟩) hu' ih h4 hn hg h6 hf hr hi hc h0
    (A := C t Y + C v Y) (B := -C t (fun _ => false)/2 + -C v (fun _ => false)/2)
  suffices hh : ∀ z, Parity g z → z d = z f →
      C t z + C v z ≤ if z e = z d then C t Y + C v Y
        else -C t (fun _ => false)/2 + -C v (fun _ => false)/2 by
    linarith only [hb hh]
  intro z hz he
  have hL := P.turn_bound hy hm' hg ht h.ep hz
  have hR := P.turn_bound hy hm hg hv h.eq' hz
  simp only [← he] at hR
  split_ifs at hL hR ⊢ <;> exact add_le_add hL hR

omit hm in
/-- For an even change that preserves all positive pairs, the
sum on the right can only use prices on the even set itself. -/
theorem Bypass.switch_gap (hl : ∀ e, (g e).1 ≠ (g e).2)
    (b : BalancedTest g u r s w (fun y => ∑ a, C a y) ρ p x H)
    (heq : ∀ v k, P.a v k ≠ 0 → sep p x (P.d v 0) (P.d v k.succ) = 2/3)
    (ho : ∀ e ∈ star g u, Y e = false)
    (hs : ∀ v, ∀ k : Fin 3, 0 < P.a v k → Y (P.d v 0) = Y (P.d v k.succ))
    {a : E} (ha : Y a = true) :
    (6 * ρ - 1) + min (w d) (w f) ≤
      5 * w e + 6 * ((1 - ρ) * (∑ k ∈ color Y true, w k) - w a) := by
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun v => C v Y - C v (fun _ => false))
    (subset_univ ({t,v} : Finset V)) (fun z _ _ => sub_nonneg.mpr (P.preserved hy (hs z)))
  rw [sum_pair h.tv] at hsub
  have hb := h.turn_gap P hy (hs v) hu hu' ih h4 hn hg h6 hr hi hc h0 ht hv b.floor (hs t)
  linarith only [hsub,hb,b.switch_mean hg hl hi P heq hy ho ha]

#print axioms PairCharges.turn_bound
#print axioms Bypass.turn_gap
#print axioms Bypass.switch_gap

end
end RailBridge.Paired
