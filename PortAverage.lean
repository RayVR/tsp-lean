import ActiveDeficit
import StarAllowance

/-!
# Average label count with two selected vertices

Only the parts without a selected vertex can have a missing color.
Each such part contributes at most one third in the mean.
The root can add at most one third. Three ports in one part prevent this increase.
-/

namespace RailBridge.Paired
open Finset PairRank
noncomputable section

variable {V E J I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] [Fintype I]
    {g : E → Option V × Option V} {e : Fin 4 → E} {b : Fin 4 → V} {r : V}
    {x : I → E → Bool} {p : I → ℝ} {l : V → J} {f : I × Bool → V → V}

theorem port_average (hg : Quartic g) (he : Ports g e)
    (hb : ∀ j, g (e j) = (none,some (b j)) ∨ g (e j) = (some (b j),none))
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, Parity g (x i))
    (hl : Function.Surjective l)
    (hf : ∀ j, Respects (interior g r) l (color (x j.1) j.2) (f j))
    (hc : ∀ i c (z : Option V → Bool), Flat g (color (x i) c) z → ∀ u v : V,
      (∃ d ∈ star g (some u), x i d = c) → (∃ d ∈ star g (some v), x i d = c) →
      z (some u) = z (some v))
    {s a : V} (hs : ∀ i c, ∃ d ∈ star g (some s), x i d = c)
    (ha : ∀ i c, ∃ d ∈ star g (some a), x i d = c)
    (hm : ∀ v, (∑ j : I × Bool, if ∀ d ∈ star g (some v), x j.1 d ≠ j.2
      then p j.1 else 0) ≤ 1/3)
    (hr : (∑ j : I × Bool, if ∀ k, x j.1 (e k) = j.2 then p j.1 else 0) ≤ 1/3) :
    3 * (∑ j : I × Bool, p j.1 * (deficit (f j) : ℝ)) ≤
      (Fintype.card J : ℝ) - 1 +
        if l s = l a ∧ (univ.filter fun k => l (b k) = l s).card ≤ 2 then 1 else 0 := by
  let U := (univ.erase (l s)).erase (l a)
  let D := (univ.filter fun k => l (b k) = l s).card ≤ 2
  have hstep (j : I × Bool) : p j.1 * (deficit (f j) : ℝ) ≤
      (∑ u ∈ U, if ∀ d ∈ star g (some (Function.surjInv hl u)), x j.1 d ≠ j.2
          then p j.1 else 0) +
        if D ∧ ∀ k, x j.1 (e k) = j.2 then p j.1 else 0 := by
    have h := active_deficit hg he hb (hx j.1) j.2 hl (hf j) (hc j.1 j.2)
      (hs j.1 j.2) (ha j.1 j.2)
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (p j.1)]
    simpa only [U,D,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,mul_ite,
      mul_one,mul_zero] using mul_le_mul_of_nonneg_left h' (hp j.1)
  have h := sum_le_sum (s := univ) fun j _ => hstep j
  rw [sum_add_distrib,sum_comm] at h
  have hU := sum_le_sum (s := U) fun u _ => hm (Function.surjInv hl u)
  rw [sum_const,nsmul_eq_mul] at hU
  have hD : (∑ j : I × Bool, if D ∧ ∀ k, x j.1 (e k) = j.2 then p j.1 else 0) ≤
      if D then 1/3 else 0 := by
    by_cases hd : D
    · simpa only [hd,true_and,↓reduceIte] using hr
    simp [hd]
  have htotal := h.trans (add_le_add hU hD)
  have hc' := card_erase_add_one (mem_univ (l s))
  rw [card_univ] at hc'
  change _ ≤ _ + if l s = l a ∧ D then _ else _
  by_cases hs' : l s = l a
  · have hn : (U.card : ℝ) + 1 = Fintype.card J := by
      unfold U
      rw [← hs',erase_idem]
      exact_mod_cast hc'
    split_ifs at htotal ⊢ <;> first | linarith | tauto
  · have hn : (U.card : ℝ) + 2 = Fintype.card J := by
      have h₁ := card_erase_add_one (show l a ∈ univ.erase (l s) by simp [Ne.symm hs'])
      have h₂ : U.card + 2 = Fintype.card J := by unfold U; omega
      exact_mod_cast h₂
    split_ifs at htotal ⊢ <;> linarith

#print axioms port_average
end
end RailBridge.Paired
