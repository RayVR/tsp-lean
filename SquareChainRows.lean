import ChainChoice

/-!
# The two ends and the internal rows of a chain

A terminal row has one copy if the matching omits the edge of the base graph.
At each internal vertex the path multiplicities give a row at the next square.
-/

namespace RailBridge.Subdivision

open Finset

variable {B : Type} [DecidableEq B] {n : ℕ}
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool))
    (t : (B × Fin n) × Bool → Bool) (D : Finset (B ⊕ (B × Bool)))
    (hD : ∀ p : B × Bool,
      (if Sum.inl p.1 ∈ D then 1 else 0) + (if Sum.inr (R p) ∈ D then 1 else 0) +
        (if Sum.inr (R (R p)) ∈ D then 1 else 0) = (1 : ℕ))

@[simp] theorem chainDouble_end (s : Bool) (p : B × Bool) :
    chainDouble hn R t D s (chainEnd (Nat.le_of_succ_le hn) p) = decide (Sum.inr p ∈ D) := by
  simp [chainDouble, extraLabel]

omit [DecidableEq B] in
theorem crossLabel_end (s : Bool) (p : B × Bool) :
    crossLabel hn R t s (chainEnd (Nat.le_of_succ_le hn) p) =
      if t (chainEnd (Nat.le_of_succ_le hn) p) then R (R p) else R p := by
  have hn0 : n - 1 ≠ 0 := by omega
  have hn1 : n - 1 ≠ 1 := by omega
  rcases p with ⟨b, _ | _⟩ <;> simp [crossLabel, chainEnd, middleFlip, hn0, hn1]

include hD in
theorem chainRow_end (s : Bool) (p : B × Bool) (hp : matchedChain D p.1 = false) :
    chainRow hn R t D s (chainEnd (Nat.le_of_succ_le hn) p) = true := by
  have h := hD p
  have hm : Sum.inl p.1 ∉ D := by simpa [matchedChain] using hp
  rw [if_neg hm] at h
  have ht : matchedChain D (chainEnd (Nat.le_of_succ_le hn) p).1.1 = false := hp
  cases hu : t (chainEnd (Nat.le_of_succ_le hn) p) <;>
    simp [chainRow, chainCross, ht, crossLabel_end, sidePort, hu] <;>
    split_ifs at h <;> first | omega | simp_all

include hD in
theorem chain_count_end (s : Bool) (p : B × Bool) :
    let a := chainPerm (Nat.le_of_succ_le hn) R
    let u := chainEnd (Nat.le_of_succ_le hn) p
    (if matchedChain D u.1.1 then 1 else 0) +
      (if chainDouble hn R t D s (a u) then 1 else 0) +
      (if chainDouble hn R t D s (a (a u)) then 1 else 0) = (1 : ℕ) := by
  simpa only [chainPerm_end, chainDouble_end, matchedChain, decide_eq_true_eq] using hD p

#print axioms chainRow_end

theorem chainDouble_step (s : Bool) (b : B) (k : ℕ) (hk : k + 1 < n) :
    let u : (B × Fin n) × Bool := ((b, ⟨k, by omega⟩), true)
    let z : (B × Fin n) × Bool := ((b, ⟨k + 1, hk⟩), false)
    let q := chainCross hn R t D s
    chainDouble hn R t D s u = !(if t z then q (twin z) else q z) ∧
    chainDouble hn R t D s z = !(if t z then q z else q (twin z)) := by
  intro u z q
  have hu : chainEnd (Nat.le_of_succ_le hn) (chainLabel u) ≠ u := by
    simp [u, chainLabel, chainEnd]
    omega
  have hz : chainEnd (Nat.le_of_succ_le hn) (chainLabel z) ≠ z := by
    simp [z, chainLabel, chainEnd]
  have hstep : chainPerm (Nat.le_of_succ_le hn) R u = z :=
    (chainPerm_step _ R b k hk).1
  have hut : u.2 = true := rfl
  have hzf : z.2 = false := rfl
  cases h : t z <;>
    simp [chainDouble, extraLabel, hu, hz, hut, hzf, hstep, h, q, chainCross]

include hD in
theorem chain_count_step (s : Bool) (b : B) (k : ℕ) (hk : k + 1 < n) :
    let u : (B × Fin n) × Bool := ((b, ⟨k, by omega⟩), true)
    let z : (B × Fin n) × Bool := ((b, ⟨k + 1, hk⟩), false)
    (if matchedChain D b then 1 else 0) +
      (if chainDouble hn R t D s u then 1 else 0) +
      (if chainDouble hn R t D s z then 1 else 0) = (1 : ℕ) := by
  intro u z
  obtain ⟨hu, hz⟩ := chainDouble_step hn R t D s b k hk
  have h := chainCross_choice hn R t D hD s z
  have h' := chainCross_choice hn R t D hD s (twin z)
  rw [twin_twin] at h'
  rw [hu, hz]
  change (if matchedChain D b then _ else _) at h h'
  cases hm : matchedChain D b <;> cases ht : t z <;>
    cases hc : chainCross hn R t D s z <;> cases hc' : chainCross hn R t D s (twin z) <;>
    simp_all

include hD in
theorem chain_count (s : Bool) (p : (B × Fin n) × Bool) :
    let a := chainPerm (Nat.le_of_succ_le hn) R
    (if matchedChain D p.1.1 then 1 else 0) +
      (if chainDouble hn R t D s (a p) then 1 else 0) +
      (if chainDouble hn R t D s (a (a p)) then 1 else 0) = (1 : ℕ) := by
  obtain ⟨p, rfl⟩ | ⟨b, k, hk, h⟩ := chainMark_cases (Nat.le_of_succ_le hn) p
  · exact chain_count_end hn R t D hD s p
  obtain ⟨hu,hz⟩ := chainPerm_step (Nat.le_of_succ_le hn) R b k hk
  have hc := chain_count_step hn R t D hD s b k hk
  rcases h with rfl | rfl <;> simp only [hu, hz]
  · exact (add_right_comm _ _ _).trans hc
  · exact hc

include hD in
theorem chainRow_step (s : Bool) (b : B) (k : ℕ) (hk : k + 1 < n) (hm : matchedChain D b = false) :
    chainRow hn R t D s ((b, ⟨k + 1, hk⟩), false) = true := by
  let u : (B × Fin n) × Bool := ((b, ⟨k, by omega⟩), true)
  let z : (B × Fin n) × Bool := ((b, ⟨k + 1, hk⟩), false)
  let a := chainPerm (Nat.le_of_succ_le hn) R
  have hu : a u = z := (chainPerm_step _ R b k hk).1
  have hz : a z = u := (chainPerm_step _ R b k hk).2
  have hm' : matchedChain D z.1.1 = false := hm
  have hh := chainCross_choice hn R t D hD s z
  rw [if_neg (by simp [hm'])] at hh
  obtain ⟨h1,h2⟩ := chainDouble_step hn R t D s b k hk
  change chainRow hn R t D s z = true
  cases ht : t z <;> simp [chainRow, hm', sidePort, ht]
  · rw [hz, hu, h2]
    change _ = !(if t z then chainCross hn R t D s z else chainCross hn R t D s (twin z))
    rw [if_neg (by simp [ht])]
    exact Bool.eq_not_of_ne hh
  · rw [hz, h1]
    change _ = !(if t z then chainCross hn R t D s (twin z) else chainCross hn R t D s z)
    rw [if_pos ht]
    exact Bool.eq_not_of_ne hh

#print axioms chain_count
#print axioms chainRow_step

end RailBridge.Subdivision
