import SendLegs
import ZeroLegCharge

/-!
# Payment for the other cities
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [DecidableEq V]

variable {A B : Finset V} {L R K : Multiset (Finset V)} {q : V → ℕ}
    {k : ℕ} {H : Finset V} {r : V} {z : ℝ}

private theorem oriented_hit
    (ho : OrientedParity r q R K z)
    (hH : ∀ i ∈ H, Even (q i)) (a b c : V)
    (hleg : ∀ i j l, i ∈ H →
      ((i = a ∧ j = b ∧ l = c) ∨ (i = b ∧ j = a ∧ l = c) ∨
        (i = c ∧ j = a ∧ l = b)) →
      lengthSum K j l < lengthSum K i j + lengthSum K i l) :
    (hits H a b c : ℝ) ≤ (K.map fun S => sends S a b c).sum := by
  apply hits_le_send_sum
  · intro i hi
    have hv := ho.1 i
    rw [Nat.even_iff.mp (hH i hi),Nat.cast_zero,zero_add] at hv
    have hχ : 0 ≤ oddCharge r q R a b c := by unfold oddCharge; positivity
    linarith [ho.2 a b c]
  · exact fun h => hleg a b c h (Or.inl ⟨rfl,rfl,rfl⟩)
  · intro h
    rw [length_symm K a b]
    exact hleg b a c h (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · intro h
    rw [length_symm K a c,length_symm K b c]
    exact hleg c a b h (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))

/-- A majority in a distant class forces a positive leg for each marked city. -/
theorem send_majority
    (ho : OrientedParity r q R K z)
    (hH : ∀ i ∈ H, Even (q i)) (a b c : V)
    (hA : 2 ≤ hits A a b c)
    (hz : ∀ i ∈ A, ∀ j ∈ A, lengthSum K i j = 0)
    (hsep : ∀ i ∈ H, ∀ j ∈ A, 0 < lengthSum K i j) :
    (hits H a b c : ℝ) ≤ (K.map fun S => sends S a b c).sum := by
  apply oriented_hit ho hH
  intro i j l hi hperm
  have hiA : i ∉ A := fun h => by
    have h1 := hsep i hi i h
    rw [hz i h i h] at h1
    omega
  have hh : 2 ≤ hits A i j l := by
    unfold hits at hA ⊢
    rcases hperm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have hjl : j ∈ A ∧ l ∈ A := by
    by_cases hj : j ∈ A <;> by_cases hl : l ∈ A <;>
      simp [hits,hiA,hj,hl] at hh ⊢
  rw [hz j hjl.1 l hjl.2]
  exact Nat.add_pos_left (hsep i hi j hjl.1) _

private theorem perm_triError (k : ℕ) (q : V → ℕ) (R : Multiset (Finset V))
    (a b c i j l : V)
    (h : (i = a ∧ j = b ∧ l = c) ∨ (i = b ∧ j = a ∧ l = c) ∨
        (i = c ∧ j = a ∧ l = b)) :
    triError k q (lengthSum R) a b c = triError k q (lengthSum R) i j l := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · unfold triError
    rw [error_symm (length_symm R) j i]
    ring
  · unfold triError
    rw [error_symm (length_symm R) j i,error_symm (length_symm R) l i]
    ring

private theorem error_lt_two_send (hk : 0 < k) (hke : Even k)
    (ho : OrientedParity r q R K z)
    (hlen : ∀ i j, lengthSum K i j = lengthSum R i j)
    (he : ∀ i j, Even (lengthSum R i j + q i + q j))
    (hH : ∀ i ∈ H, Even (q i) ∧ ¬ k ∣ q i) (a b c : V)
    (helt : triError k q (lengthSum R) a b c < 2) :
    (hits H a b c : ℝ) ≤ (K.map fun S => sends S a b c).sum := by
  apply oriented_hit ho (fun i hi => (hH i hi).1)
  intro i j l hi hperm
  simp only [hlen]
  have hh := lengthSum_triangle R j i l
  rw [length_symm R j i] at hh
  apply lt_of_le_of_ne hh
  intro h
  rw [perm_triError k q R a b c i j l hperm] at helt
  exact (not_lt.mpr (zero_even_charge hk hke q R he i j l h.symm
    (hH i hi).1 (hH i hi).2)) helt

theorem core_payment (hk : 0 < k) (hke : Even k)
    (ho : OrientedParity r q R K z)
    (hlen : ∀ i j, lengthSum K i j = lengthSum R i j)
    (hr : ∀ S ∈ R, r ∉ S)
    (he : ∀ i j, Even (lengthSum R i j + q i + q j))
    (hH : ∀ i ∈ H, Even (q i) ∧ ¬ k ∣ q i) (a b c : V) :
    (hits H a b c : ℝ) - contained H a b c + oddCharge r q R a b c ≤
      triError k q (lengthSum R) a b c + (K.map fun S => sends S a b c).sum := by
  by_cases ht : 2 ≤ triError k q (lengthSum R) a b c
  · have hm : (hits H a b c : ℝ) - contained H a b c ≤ 2 := by
      have hh : hits H a b c ≤ 3 := by unfold hits; split_ifs <;> omega
      unfold contained
      split
      · have h : (hits H a b c : ℝ) = 3 := by exact_mod_cast (by assumption : hits H a b c = 3)
        linarith
      rw [sub_zero]
      exact_mod_cast (show hits H a b c ≤ 2 by omega)
    have hs : 0 ≤ (K.map fun S => sends S a b c).sum := by
      refine Multiset.sum_nonneg ?_
      intro s hs
      obtain ⟨S,_,rfl⟩ := Multiset.mem_map.mp hs
      unfold sends
      split <;> norm_num
    linarith [oddCharge_gap hk hke r q R hr he a b c ht]
  have hh := error_lt_two_send hk hke ho hlen he hH a b c (lt_of_not_ge ht)
  have hn : 0 ≤ contained H a b c := by unfold contained; split <;> norm_num
  linarith [oddCharge_le_triError hk hke r q R hr he a b c]

#print axioms send_majority
#print axioms core_payment
end
end HalfCuts
