import Mathlib.Tactic

namespace XorExpansion

/-- This theorem gives a Boolean vector at Hamming distance `n` or more from each output of `f`. -/
theorem distant_signs {I V : Type} [Fintype I] [Fintype V] {n : ℕ} (hn : 0 < n)
    (hi : Fintype.card I = 16*n) (hv : Fintype.card V = 3*n)
    (f : (V → Bool) → I → Bool) :
    ∃ b : I → Bool, ∀ x : V → Bool,
      n ≤ (Finset.univ.filter (fun i => f x i ≠ b i)).card := by
  classical
  let w : (V → Bool) → (I → Bool) → ℕ :=
    fun x b => ∏ i : I, if f x i = b i then 2 else 1
  have hsum_b : ∀ x : V → Bool, ∑ b : I → Bool, w x b = 3 ^ (16 * n) := by
    intro x
    calc
      ∑ b : I → Bool, w x b
        = ∏ i : I, ∑ c : Bool, (if f x i = c then (2 : ℕ) else 1) := by
            simpa [w] using
              (Fintype.prod_sum (fun i (c : Bool) => if f x i = c then (2 : ℕ) else 1)).symm
      _ = ∏ _i : I, (3 : ℕ) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            cases f x i <;> decide
      _ = 3 ^ (16 * n) := by
            simp [hi]
  have htotal : ∑ x : V → Bool, ∑ b : I → Bool, w x b = 2 ^ (3 * n) * 3 ^ (16 * n) := by
    simp [hsum_b, hv]
  by_contra h
  push_neg at h
  have hlower : ∀ b : I → Bool, 2 ^ (15 * n) ≤ ∑ x : V → Bool, w x b := by
    intro b
    obtain ⟨x, hx⟩ := h b
    have hcard :
        (Finset.univ.filter (fun i : I => f x i = b i)).card +
          (Finset.univ.filter (fun i : I => f x i ≠ b i)).card = 16 * n := by
      simpa [hi] using
        Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I))
          (p := fun i => f x i = b i)
    have hge : 15 * n ≤ (Finset.univ.filter (fun i : I => f x i = b i)).card := by
      omega
    have hw : w x b = 2 ^ (Finset.univ.filter (fun i : I => f x i = b i)).card := by
      simp [w, Finset.prod_ite]
    calc
      2 ^ (15 * n) ≤ 2 ^ (Finset.univ.filter (fun i : I => f x i = b i)).card :=
        Nat.pow_le_pow_right (by decide) hge
      _ = w x b := hw.symm
      _ ≤ ∑ x' : V → Bool, w x' b :=
        Finset.single_le_sum (f := fun x' => w x' b) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ x)
  have hsum_lower :
      2 ^ (16 * n) * 2 ^ (15 * n) ≤ ∑ x : V → Bool, ∑ b : I → Bool, w x b := by
    calc
      2 ^ (16 * n) * 2 ^ (15 * n)
        = ∑ _b : I → Bool, 2 ^ (15 * n) := by
            simp [hi]
      _ ≤ ∑ b : I → Bool, ∑ x : V → Bool, w x b :=
            Finset.sum_le_sum fun b _ => hlower b
      _ = ∑ x : V → Bool, ∑ b : I → Bool, w x b :=
            Finset.sum_comm
  have hlt : 2 ^ (3 * n) * 3 ^ (16 * n) < 2 ^ (16 * n) * 2 ^ (15 * n) := by
    have hbase : 2 ^ 3 * 3 ^ 16 < 2 ^ 16 * 2 ^ 15 := by decide
    have hpow := pow_lt_pow_left₀ hbase (Nat.zero_le _) hn.ne'
    simpa only [mul_pow, ← pow_mul] using hpow
  omega

#print axioms distant_signs

end XorExpansion
