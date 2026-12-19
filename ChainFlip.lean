import SquareChainRows

/-!
# The cost of one repair on each matched chain

Choose the first or the second internal pair of paths.
One row of that pair has two copies on a matched chain.
On an unmatched chain the second square changes which row has a copy.
-/

namespace RailBridge.Subdivision

open Finset

variable {B : Type} [DecidableEq B] {n : ℕ}
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool))
    (t : (B × Fin n) × Bool → Bool) (D : Finset (B ⊕ (B × Bool)))
    (hD : ∀ p : B × Bool,
      (if Sum.inl p.1 ∈ D then 1 else 0) + (if Sum.inr (R p) ∈ D then 1 else 0) +
        (if Sum.inr (R (R p)) ∈ D then 1 else 0) = (1 : ℕ))

include hD in
theorem chainCross_flip (p : (B × Fin n) × Bool) (hm : matchedChain D p.1.1 = false) :
    chainCross hn R t D true p = (chainCross hn R t D false p ^^ decide (p.1.2.val = 1)) := by
  by_cases h : p.1.2.val = 1
  · have hne := chainCross_choice hn R t D hD false p
    rw [if_neg (by simp [hm])] at hne
    have hl : crossLabel hn R t true p = crossLabel hn R t false (twin p) := by
      simp [crossLabel, middleFlip, h, twin]
    rw [decide_eq_true h, Bool.xor_true, Bool.eq_not_of_ne hne.symm |>.symm]
    simp only [chainCross, hl]
  simp [chainCross, crossLabel, middleFlip, h]

theorem chainDouble_cross (b : B) (k : ℕ) (hk : k + 1 < n) :
    let u : (B × Fin n) × Bool := ((b, ⟨k, by omega⟩), true)
    let z : (B × Fin n) × Bool := ((b, ⟨k + 1, hk⟩), false)
    let a := chainPerm (Nat.le_of_succ_le hn) R
    ∃ p : (B × Fin n) × Bool, p.1 = z.1 ∧
      ∀ s : Bool, chainDouble hn R t D s (sidePort a t u true).1 = !chainCross hn R t D s p := by
  intro u z a
  have hu : a u = z := (chainPerm_step _ R b k hk).1
  have hz : a z = u := (chainPerm_step _ R b k hk).2
  have hd (s : Bool) :
      chainDouble hn R t D s u =
        !(if t z then chainCross hn R t D s (twin z) else chainCross hn R t D s z) ∧
      chainDouble hn R t D s z =
        !(if t z then chainCross hn R t D s z else chainCross hn R t D s (twin z)) :=
    chainDouble_step hn R t D s b k hk
  cases h₁ : t u <;> cases h₂ : t z
  · exact ⟨z, rfl, fun s => by simp [sidePort, h₁, h₂, hu, hz, (hd s).1]⟩
  · exact ⟨twin z, rfl, fun s => by simp [sidePort, h₁, h₂, hu, hz, (hd s).1]⟩
  · exact ⟨twin z, rfl, fun s => by simp [sidePort, h₁, h₂, hu, hz, (hd s).2]⟩
  · exact ⟨z, rfl, fun s => by simp [sidePort, h₁, h₂, hu, hz, (hd s).2]⟩

include hD in
theorem chainRow_flip (p : (B × Fin n) × Bool) (hm : matchedChain D p.1.1 = false)
    (hp : p.2 = true) (hk : p.1.2.val < 2) :
    chainRow hn R t D true p = !chainRow hn R t D false p := by
  obtain ⟨⟨b,k⟩,u⟩ := p
  change u = true at hp
  subst u
  change k.val < 2 at hk
  let p := ((b,k), true)
  obtain ⟨q, hq, he⟩ := chainDouble_cross hn R t D b k.val (by omega)
  have hm' : matchedChain D q.1.1 = false := by rw [hq]; exact hm
  have hf := chainCross_flip hn R t D hD p hm
  have hg := chainCross_flip hn R t D hD q hm'
  have hk' : q.1.2.val = k.val + 1 := by rw [hq]
  let a := chainPerm (Nat.le_of_succ_le hn) R
  have hr (s : Bool) : chainRow hn R t D s p = (chainCross hn R t D s p ==
      !chainCross hn R t D s q) := by
    change (!matchedChain D (b,k).1 && (chainCross hn R t D s p ==
      chainDouble hn R t D s (sidePort a t p true).1)) = _
    rw [he]
    have hmb : matchedChain D (b,k).1 = false := hm
    simp [hmb]
  change chainRow hn R t D true p = !chainRow hn R t D false p
  rw [hr, hr, hf, hg, hk']
  have hp' : p.1.2.val = k.val := rfl
  rw [hp']
  rcases (by omega : k.val = 0 ∨ k.val = 1) with h | h <;>
    cases chainCross hn R t D false p <;> cases chainCross hn R t D false q <;> simp [h]

include hD in
theorem chainRow_budget (p : (B × Fin n) × Bool) (A : ℝ) (hA : 0 ≤ A) :
    (∑ s : Bool,
      ((if chainRow hn R t D s p then A else 0) +
        2 * (if chainRepair D s p then A else 0))) ≤
      if p.2 && decide (p.1.2.val < 2) then
        (if Sum.inl p.1.1 ∈ D then 2 * A else A)
      else (if Sum.inl p.1.1 ∈ D then 0 else 2 * A) := by
  rw [Fintype.sum_bool]
  by_cases hm : Sum.inl p.1.1 ∈ D
  · have h (s) : chainRow hn R t D s p = false := by simp [chainRow, matchedChain, hm]
    rcases (show p.1.2.val = 0 ∨ p.1.2.val = 1 ∨ 2 ≤ p.1.2.val by omega) with he | he | he
    · simp [chainRepair, h, matchedChain, hm, he]
    · simp [chainRepair, h, matchedChain, hm, he]
    · have h0 : p.1.2.val ≠ 0 := by omega
      have h1 : p.1.2.val ≠ 1 := by omega
      simp [chainRepair, h, matchedChain, hm, h0, h1, Nat.not_lt.mpr he]
  simp only [chainRepair, matchedChain, hm, decide_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, mul_zero, add_zero]
  by_cases h : (p.2 && decide (p.1.2.val < 2)) = true
  · rw [if_pos h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [chainRow_flip hn R t D hD p (by simpa [matchedChain] using hm) h.1 h.2]
    cases chainRow hn R t D false p <;> simp
  rw [if_neg h]
  split_ifs <;> linarith

#print axioms chainRow_flip
#print axioms chainRow_budget

end RailBridge.Subdivision
