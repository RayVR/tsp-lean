import ReserveTrees

/-!
# The cuts of a prescribed first row

A connected row with two pins and the size of a tree has
degree two at every vertex after closure. The number of edges
inside a shore therefore determines its cut.
-/

namespace CutParityLaw.Six

open Finset RailBridge
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} {a : Fin 4 → V} {p : Pattern}

private theorem incidence (hl : ∀ e, (g e).1 ≠ (g e).2) (a : Fin 4 → V)
    (m : E → ℕ) (b : Fin 4 → ℕ) (z : V → Bool) :
    (∑ v, if z v then (crossing g m (fun u => decide (u = v)) +
        ∑ j, if a j = v then b j else 0) else 0) =
      crossing g m z + (∑ j, if z (a j) then b j else 0) +
      2 * ∑ e, if z (g e).1 ∧ z (g e).2 then m e else 0 := by
  simp only [ite_add_zero,crossing,ite_sum_zero,sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin 4))),
    add_right_comm (∑ e, if z (g e).1 ≠ z (g e).2 then m e else 0) _ _,mul_sum,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro e _
    have h (v) : (if z v then
        if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then m e else 0 else 0) =
        (if (g e).1 = v then if z (g e).1 then m e else 0 else 0) +
        (if (g e).2 = v then if z (g e).2 then m e else 0 else 0) := by
      by_cases h₁ : (g e).1 = v
      · subst v
        simp [(hl e).symm]
      by_cases h₂ : (g e).2 = v
      · subst v
        simp [hl]
      simp [h₁,h₂]
    simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    cases z (g e).1 <;> cases z (g e).2 <;> simp [two_mul]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (a j) (by intro v _ hv; simp [Ne.symm hv]) (by simp)]
  simp

private theorem incidence_pins (hl : ∀ e, (g e).1 ≠ (g e).2) (a : Fin 4 → V)
    (m : E → ℕ) (p : Pattern) (z : V → Bool) :
    (∑ v, if z v then crossing g m (fun u => decide (u = v)) +
        pins p ((fun u => decide (u = v)) ∘ a) else 0) =
      crossing g m z + pins p (z ∘ a) +
      2 * ∑ e, if z (g e).1 ∧ z (g e).2 then m e else 0 := by
  simpa only [pins,Function.comp_apply,decide_eq_true_eq] using
    incidence hl a m (fun j => (parity p j).toNat) z

theorem regular_counts (hr : RegularShore g a) (z : V → Bool) :
    4 * (univ.filter fun v => z v).card =
      outlet g a z + 2 * ∑ e, if z (g e).1 ∧ z (g e).2 then 1 else 0 := by
  have hnat (x : Bool) : x.toNat = if x then 1 else 0 := by cases x <;> rfl
  have hs (v) : crossing g (fun _ => 1) (fun u => decide (u = v)) +
      (∑ j, if a j = v then 1 else 0) = 4 := by
    simpa only [outlet,hnat,decide_eq_true_eq] using
      hr.single v (fun u => decide (u = v)) (by simp)
  have h := incidence hr.loopless a (fun _ => 1) (fun _ => 1) z
  rw [show (∑ v, if z v then (crossing g (fun _ => 1) (fun u => decide (u = v)) +
        ∑ j, if a j = v then 1 else 0) else 0) = 4 * (univ.filter fun v => z v).card by
          simp only [hs]
          simp only [← sum_filter,sum_const,smul_eq_mul,Nat.cast_id,mul_comm]] at h
  simpa only [outlet,hnat] using h

omit [Fintype V] [DecidableEq V] in
theorem row_cut {M : E → ℕ} (h : Fills g a p M) (hp : p.1 < 3)
    (z : V → Bool) (hz : ∃ v, z v = true) : 2 ≤ crossing g M z + pins p (z ∘ a) := by
  have ht : (∑ j, (parity p j).toNat) = 2 := by
    exact (show ∀ p : Pattern, p.1 < 3 → (∑ j, (parity p j).toNat) = 2 by
      simp only [Fin.sum_univ_four]; decide) _ hp
  obtain ⟨v,hv⟩ := hz
  by_cases h₀ : crossing g M z = 0
  · have hc (u : V) : z u = true := by
      refine (h.connected z ?_ u v).trans hv
      intro e he
      apply Classical.byContradiction
      intro hn
      have he' := (mem_filter.mp he).2
      have hs := single_le_sum (s := univ)
        (f := fun e => if z (g e).1 ≠ z (g e).2 then M e else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ e)
      simp only [if_pos (show z (g e).1 ≠ z (g e).2 from hn)] at hs
      exact not_le_of_gt he' (hs.trans_eq h₀)
    simp only [h₀,zero_add,pins,Function.comp_apply,hc,if_true,ht,le_refl]
  obtain ⟨k,hk⟩ := h.even z
  omega

/-- The edge count of a tree and the two odd pins force a spanning path. -/
theorem path_counts {M : E → ℕ} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : Fills g a p M) (hp : p.1 < 3) (hm : (∑ e, M e) + 1 = Fintype.card V)
    (z : V → Bool) :
    2 * (univ.filter fun v => z v).card = crossing g M z + pins p (z ∘ a) +
      2 * ∑ e, if z (g e).1 ∧ z (g e).2 then M e else 0 := by
  let d (v : V) := crossing g M (fun u => decide (u = v)) +
    pins p ((fun u => decide (u = v)) ∘ a)
  have hlo (v : V) (_ : v ∈ univ) : 2 ≤ d v :=
    row_cut h hp _ ⟨v,by simp⟩
  have ht : pins p (fun _ => true) = 2 := by
    exact (show ∀ p : Pattern, p.1 < 3 → pins p (fun _ => true) = 2 by
      simp only [pins,Fin.sum_univ_four]; decide) _ hp
  have hsum : (∑ _ : V, 2) = ∑ v, d v := by
    have hx := incidence_pins hl a M p (fun _ => true)
    rw [show ((fun _ : V => true) ∘ a) = (fun _ => true) from rfl,ht] at hx
    have hy : crossing g M (fun _ => true) = 0 := by simp [crossing]
    simp only [hy,zero_add,if_true,and_self] at hx
    change (∑ v, d v) = _ at hx
    rw [hx,sum_const,smul_eq_mul,card_univ,← hm]
    ring
  have hd (v) : d v = 2 := ((sum_eq_sum_iff_of_le hlo).mp hsum v (mem_univ v)).symm
  rw [← incidence_pins hl]
  change _ = ∑ v, if z v then d v else 0
  simp only [hd,← sum_filter,sum_const,smul_eq_mul,Nat.cast_id,mul_comm]

#print axioms regular_counts
#print axioms path_counts

end
end CutParityLaw.Six
