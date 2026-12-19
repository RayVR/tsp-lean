import OptimalLoad

/-!
# Eventual periodicity of the minimum budget

The excess above an attained rational slope is a nonnegative integer after scaling.
The excess cannot increase on the addition of an optimal list.
It thus becomes constant in each residue class.
-/

namespace RailBridge

private theorem antitone_eventually_constant (a : ℕ → ℕ) (ha : Antitone a) :
    ∃ k, ∀ n, k ≤ n → a n = a k := by
  let s : Set ℕ := Set.range a
  have hs : s.Nonempty := ⟨a 0, ⟨0, rfl⟩⟩
  obtain ⟨k, hk⟩ := Nat.sInf_mem hs
  refine ⟨k, fun n hkn ↦ ?_⟩
  have hle : a n ≤ a k := ha hkn
  have hmin : a k ≤ a n := by
    rw [hk]
    exact Nat.sInf_le ⟨n, rfl⟩
  exact Nat.le_antisymm hle hmin

/-- An attained lower bound on the slope gives an eventual affine period. -/
theorem load_period (P : ℕ → ℕ → Prop) (hfinite : ∀ m, ∃ b, P m b)
    (hmono : ∀ {m b c}, P m b → b ≤ c → P m c)
    (hadd : ∀ {m b n c}, P m b → P n c → P (m + n) (b + c))
    {q p : ℕ} (hq : 0 < q) (hqp : P q p)
    (hlower : ∀ {m b}, P m b → p * m ≤ q * b) :
    ∃ N, ∀ m, N ≤ m → ∀ b, P (m + q) (b + p) ↔ P m b := by
  classical
  let f (m : ℕ) := Nat.find (hfinite m)
  have hf_spec (m : ℕ) : P m (f m) := Nat.find_spec (hfinite m)
  have hf_le {m b} (h : P m b) : f m ≤ b := Nat.find_min' (hfinite m) h
  have hf_lower (m : ℕ) : p * m ≤ q * f m := hlower (hf_spec m)
  have hf_step (m : ℕ) : f (m + q) ≤ f m + p := hf_le (hadd (hf_spec m) hqp)
  let defect : ℕ → ℕ := fun m ↦ q * f m - p * m
  have hdefect_step (m : ℕ) : defect (m + q) ≤ defect m := by
    dsimp [defect]
    calc
      q * f (m + q) - p * (m + q) ≤
          q * (f m + p) - p * (m + q) :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_left q (hf_step m)) _
      _ = q * f m - p * m := by
        simpa [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.add_left_comm,
          Nat.add_comm] using Nat.add_sub_add_right (q * f m) (q * p) (p * m)
  have hseq (r : Fin q) : Antitone (fun n ↦ defect (r + q * n)) := by
    apply antitone_nat_of_succ_le
    intro n
    simpa [Nat.mul_succ, Nat.add_assoc] using hdefect_step (r + q * n)
  choose k hk using fun r : Fin q ↦
    antitone_eventually_constant (fun n ↦ defect (r + q * n)) (hseq r)
  let K := ∑ r : Fin q, k r
  refine ⟨q * K, fun m hm b ↦ ⟨fun h ↦ ?_,fun h ↦ hadd h hqp⟩⟩
  let r : Fin q := ⟨m % q, Nat.mod_lt m hq⟩
  have hkK : k r ≤ K := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  have hKdiv : K ≤ m / q := by
    apply (Nat.le_div_iff_mul_le hq).2
    simpa [Nat.mul_comm] using hm
  have hrm : (r : ℕ) + q * (m / q) = m := by
    simpa [r, Nat.mul_comm] using (Nat.mod_add_div m q)
  have hconst := hk r (m / q) (hkK.trans hKdiv)
  have hconst' := hk r (m / q + 1) (hkK.trans (Nat.le_add_right_of_le hKdiv))
  have heq : defect (m + q) = defect m := by
    have harg0 : (r : ℕ) + q * (m / q) = m := hrm
    have harg1 : (r : ℕ) + q * (m / q + 1) = m + q := by
      rw [Nat.mul_succ, ← Nat.add_assoc, hrm]
    calc
      defect (m + q) = defect ((r : ℕ) + q * (m / q + 1)) :=
        congrArg defect harg1.symm
      _ = defect ((r : ℕ) + q * (m / q)) := hconst'.trans hconst.symm
      _ = defect m := congrArg defect harg0
  have hcur : defect m + p * m = q * f m := by
    exact Nat.sub_add_cancel (hf_lower m)
  have hnext : defect (m + q) + p * (m + q) = q * f (m + q) := by
    exact Nat.sub_add_cancel (hf_lower (m + q))
  have he : f (m + q) = f m + p := by
    apply Nat.mul_left_cancel hq
    rw [Nat.mul_add, ← hnext, heq, Nat.mul_add, ← Nat.add_assoc, hcur, Nat.mul_comm p q]
  have hle := hf_le h
  rw [he] at hle
  exact hmono (hf_spec m) (Nat.le_of_add_le_add_right hle)

#print axioms load_period

end RailBridge
