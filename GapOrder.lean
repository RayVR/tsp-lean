import GapPorts

/-!
# Order of four active ports on a cycle

The cycle has four active ports.
No two inactive ports are consecutive.
The four active ports in index order step around the cycle and skip each inactive port.
-/

namespace CircuitSwitch

/-- Four active ports on a cycle have a cyclic order that skips inactive ports. -/
theorem gap_order {n : ℕ} [NeZero n] (b : Fin n → Bool)
    (hc : (Finset.univ.filter fun i => b i = false).card = 4)
    (hs : ∀ i, b i = true → b (i+1) = false) :
    ∃ r : Fin 4 → Fin n, Function.Injective r ∧ (∀ i, b i = false ↔ ∃ k, r k = i) ∧
      ∀ k, (if b (r k+1) then r k+1+1 else r k+1) = r (k+1) := by
  have hn : 4 ≤ n := by
    rw [← hc]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  let S : Finset (Fin n) := Finset.univ.filter fun i => b i = false
  let e : Fin 4 ↪o Fin n := S.orderEmbOfFin hc
  have hcov : ∀ i, b i = false ↔ ∃ k, e k = i := by
    intro i
    have hmem : i ∈ S ↔ b i = false := by simp [S]
    rw [← hmem, ← Finset.mem_coe, ← S.range_orderEmbOfFin hc, Set.mem_range]
  have hfalse (k : Fin 4) : b (e k) = false := (hcov (e k)).mpr ⟨k, rfl⟩
  have hbounds {i : Fin n} (hi : b i = false) : e 0 ≤ i ∧ i ≤ e 3 := by
    obtain ⟨m, rfl⟩ := (hcov i).mp hi
    exact ⟨e.monotone (Fin.zero_le m), e.monotone (Fin.le_last m)⟩
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hadd (x : Fin n) : (x + 1).val = (x.val + 1) % n := by
    rw [Fin.val_add, h1]
  refine ⟨e, e.injective, hcov, fun k => ?_⟩
  by_cases hk : k.val < 3
  · have hk1 : (k + 1).val = k.val + 1 := by
      change (k.val + 1) % 4 = k.val + 1
      omega
    have hlt : e k < e (k + 1) := e.strictMono (by exact Fin.lt_def.mpr (by omega))
    have hvlt : (e k).val < (e (k + 1)).val := hlt
    have hv1 : (e k + 1).val = (e k).val + 1 := by
      rw [hadd, Nat.mod_eq_of_lt (by omega)]
    cases hb : b (e k + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m, hm⟩ := (hcov (e k + 1)).mp hb
      have hkm : k < m := e.lt_iff_lt.mp (by rw [hm]; exact Fin.lt_def.mpr (by omega))
      have hle : k + 1 ≤ m := Fin.le_def.mpr (by rw [hk1]; exact hkm)
      have hele : (e (k + 1)).val ≤ (e m).val := e.monotone hle
      exact Fin.ext (by rw [hm] at hele; omega)
    · simp only [↓reduceIte]
      have hne : e k + 1 ≠ e (k + 1) := by
        intro heq
        have := hfalse (k + 1)
        rw [← heq, hb] at this
        exact Bool.noConfusion this
      have hne_val : (e k + 1).val ≠ (e (k + 1)).val := fun h => hne (Fin.ext h)
      have hv2 : (e k + 1 + 1).val = (e k).val + 2 := by
        rw [hadd, hv1, Nat.mod_eq_of_lt (by omega)]
      have hb2 : b (e k + 1 + 1) = false := hs (e k + 1) hb
      obtain ⟨m, hm⟩ := (hcov (e k + 1 + 1)).mp hb2
      have hkm : k < m := e.lt_iff_lt.mp (by rw [hm]; exact Fin.lt_def.mpr (by omega))
      have hle : k + 1 ≤ m := Fin.le_def.mpr (by rw [hk1]; exact hkm)
      have hele : (e (k + 1)).val ≤ (e m).val := e.monotone hle
      exact Fin.ext (by rw [hm] at hele; omega)
  · have hk3 : k = 3 := Fin.ext (by omega)
    subst hk3
    change (if b (e 3 + 1) then e 3 + 1 + 1 else e 3 + 1) = e 0
    have hhi : n - 2 ≤ (e 3).val := by
      by_contra! hlt
      have hv1 : (e 3 + 1).val = (e 3).val + 1 := by
        rw [hadd, Nat.mod_eq_of_lt]
        omega
      have hv2 : (e 3 + 1 + 1).val = (e 3).val + 2 := by
        rw [hadd, hv1, Nat.mod_eq_of_lt]
        omega
      cases hb1 : b (e 3 + 1)
      · have hle : (e 3 + 1).val ≤ (e 3).val := (hbounds hb1).2
        omega
      · have hb2 : b (e 3 + 1 + 1) = false := hs (e 3 + 1) hb1
        have hle : (e 3 + 1 + 1).val ≤ (e 3).val := (hbounds hb2).2
        omega
    by_cases hlast : (e 3).val = n - 1
    · have hzero : e 3 + 1 = 0 := Fin.ext (by
        rw [hadd]
        have : (e 3).val + 1 = n := by omega
        rw [this, Nat.mod_self]
        rfl)
      rw [hzero]
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Fin.ext (by have hle : (e 0).val ≤ (0 : Fin n).val := (hbounds hb0).1; rw [Fin.val_zero] at hle ⊢; omega)
      · simp only [↓reduceIte]
        have hne : e 0 ≠ 0 := by
          intro heq
          have := hfalse 0
          rw [heq, hb0] at this
          exact Bool.noConfusion this
        have hne_val : (e 0).val ≠ 0 := fun h => hne (Fin.ext h)
        have hb1 : b (0 + 1) = false := hs 0 hb0
        have hle : (e 0).val ≤ (0 + 1 : Fin n).val := (hbounds hb1).1
        have h01 : (0 + 1 : Fin n).val = 1 := by
          rw [hadd, Fin.val_zero]
          exact Nat.mod_eq_of_lt (by omega)
        exact Fin.ext (by omega)
    · have hpen : (e 3).val = n - 2 := by omega
      have hv1 : (e 3 + 1).val = n - 1 := by
        rw [hadd, Nat.mod_eq_of_lt (by omega)]
        omega
      have hb1 : b (e 3 + 1) = true := by
        cases hb : b (e 3 + 1)
        · have hle : (e 3 + 1).val ≤ (e 3).val := (hbounds hb).2
          omega
        · rfl
      rw [hb1]
      simp only [↓reduceIte]
      have hzero : e 3 + 1 + 1 = 0 := Fin.ext (by
        rw [hadd, hv1]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
        rfl)
      rw [hzero]
      have hb0 : b 0 = false := by
        have := hs (e 3 + 1) hb1
        rwa [hzero] at this
      exact Fin.ext (by have hle : (e 0).val ≤ (0 : Fin n).val := (hbounds hb0).1; rw [Fin.val_zero] at hle ⊢; omega)

#print axioms gap_order

end CircuitSwitch
