import SlotMatching
import SlotDistance
import SlotFee

/-!
# Circle fee sum

Each circle gives a tour of the slot midpoints.
-/

namespace FundamentalMatch
open Finset

variable {I W F K : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H : W → W} {pi : W → F}
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))

include hM hMi hHi hc hv

omit [DecidableEq I] [DecidableEq W] [DecidableEq F] in
/-- The sum of turn fees on all fibers has an upper bound from the matching cost and the link cost. -/
theorem circle_fee_sum
    (κ : (F × K) ≃ (I × Bool))
    (hκ : ∀ z a, pi (v ((κ (z,a)).1, (κ (z,a)).2, false)) = z)
    (hk : 4 ≤ Fintype.card K)
    (c : W → W → ℝ) (cs : ∀ x y, c x y = c y x) (cz : ∀ x, c x x = 0)
    (ct : ∀ x y z, c x z ≤ c x y + c y z) :
    (∑ a : K, ∑ b : K, if a = b then 0 else
      ∑ z, (∑ i, ∑ j, turnFee (fun a : K => fun d => v ((κ (z,a)).1,(κ (z,a)).2,d)) c a b i j) / 4) ≤
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1) *
        (((∑ p, c p (M p)) / 2) / 3 +
         (1 / 3 - 4 / (3 * (Fintype.card K : ℝ))) *
           ∑ x : I × Bool, c (v (x.1,x.2,false)) (v (x.1,x.2,true))) := by
  haveI : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpi : ∀ z a d, pi (v ((κ (z,a)).1, (κ (z,a)).2, d)) = z := fun z a d => by
    cases d
    · exact hκ z a
    · rw [show true = !false from rfl, ← hv, hHi, hκ]
  have hMsum :
      (∑ z : F, ∑ x : K × Bool,
        c (v ((κ (z,x.1)).1,(κ (z,x.1)).2,x.2)) (M (v ((κ (z,x.1)).1,(κ (z,x.1)).2,x.2)))) =
      ∑ p : W, c p (M p) := by
    rw [← Equiv.sum_comp v (fun p => c p (M p))]
    simp_rw [Fintype.sum_prod_type]
    rw [← Fintype.sum_prod_type (fun x : I × Bool => ∑ d : Bool, c (v (x.1, x.2, d)) (M (v (x.1, x.2, d))))]
    rw [← Equiv.sum_comp κ (fun x : I × Bool => ∑ d : Bool, c (v (x.1, x.2, d)) (M (v (x.1, x.2, d))))]
    rw [Fintype.sum_prod_type]
  have hHsum :
      (∑ z : F, ∑ a : K, c (v ((κ (z,a)).1,(κ (z,a)).2,false)) (v ((κ (z,a)).1,(κ (z,a)).2,true))) =
      ∑ x : I × Bool, c (v (x.1, x.2, false)) (v (x.1, x.2, true)) := by
    rw [← Equiv.sum_comp κ (fun x : I × Bool => c (v (x.1, x.2, false)) (v (x.1, x.2, true)))]
    rw [Fintype.sum_prod_type]
  have hite : ∀ (p : Prop) [Decidable p] (f : F → ℝ),
      (if p then 0 else ∑ z, f z) = ∑ z, if p then 0 else f z := fun p _ f => by split_ifs <;> simp
  simp_rw [hite]
  rw [sum_congr rfl (fun _ _ => sum_comm), sum_comm]
  conv_rhs =>
    rw [← hMsum, ← hHsum, sum_div, sum_div]
    arg 2; arg 2; rw [mul_sum]
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun z _ => ?_
  set w : K → Bool → W := fun a d => v ((κ (z,a)).1, (κ (z,a)).2, d)
  have hinj : Function.Injective (Function.uncurry w) := by
    rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
    have h1 := v.injective h
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (Prod.mk.inj (κ.injective (Prod.ext h1.1 h1.2.1))).2 h1.2.2
  have hpre : ∀ y, pi y = z ↔ ∃ a t, w a t = y := fun y =>
    ⟨fun hy => by
      obtain ⟨⟨i, b, d⟩, rfl⟩ := v.surjective y
      obtain ⟨⟨z', a⟩, hκ'⟩ := κ.surjective (i, b)
      have heq : v ((κ (z',a)).1, (κ (z',a)).2, d) = v (i, b, d) := by simp [hκ']
      have hz : z' = z := by rw [← hpi z' a d, heq, hy]
      subst hz
      exact ⟨a, d, heq⟩,
     fun ⟨a, t, h⟩ => h ▸ hpi z a t⟩
  obtain ⟨P, hP, hPM, hconn⟩ := slot_matching hM hMi hHi hc z w hinj hpre (fun a t => hv _ _ t)
  have hdist := slot_distance_sum w P hP hconn c cs cz ct
  simp_rw [hPM] at hdist
  exact slot_fee_sum hk w M c cs cz ct hdist

#print axioms circle_fee_sum

end FundamentalMatch
