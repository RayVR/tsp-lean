import CutObjectives

/-!
# A short walk through eight optional positions

Deleting empty positions from an eight-position cycle keeps its total budget.
-/

namespace FractionalCuts

open TSPRealTours

private def scan {V : Type} (d : V → V → ℕ) (q : ℕ → Option V)
    (r u : V) (k : ℕ) : ℕ → ℕ
  | 0 => d u r
  | n + 1 =>
      match q k with
      | none => scan d q r u (k + 1) n
      | some v => d u v + scan d q r v (k + 1) n

private def values {V : Type} (q : ℕ → Option V) (k : ℕ) : ℕ → List V
  | 0 => []
  | n + 1 =>
      match q k with
      | none => values q (k + 1) n
      | some v => v :: values q (k + 1) n

private theorem scan_cast {V : Type} (d : V → V → ℕ) (q : ℕ → Option V)
    (r u : V) (k n : ℕ) :
    (scan d q r u k n : ℝ) =
      pathCost (fun x y => (d x y : ℝ)) u (values q k n) r := by
  induction n generalizing k u with
  | zero => rfl
  | succ n ih =>
      cases hq : q k with
      | none => simp [scan, values, hq, ih]
      | some v => simp [scan, values, hq, ih, pathCost]

private theorem mem_values {V : Type} (q : ℕ → Option V) {k n i : ℕ} {v : V}
    (hki : k ≤ i) (hi : i < k + n) (hq : q i = some v) :
    v ∈ values q k n := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      by_cases hik : i = k
      · subst i
        simp [values, hq]
      have hlt : k < i := lt_of_le_of_ne hki (Ne.symm hik)
      cases hk : q k with
      | none =>
          simp only [values, hk]
          apply ih (k := k + 1)
          · omega
          · omega
      | some w =>
          simp only [values, hk, List.mem_cons]
          exact Or.inr (ih (k := k + 1) (by omega) (by omega))

private theorem scan_le {V : Type} (d : V → V → ℕ) (q : ℕ → Option V) (r : V)
    (hpair : ∀ i j u v, i < j → j < 8 → q i = some u → q j = some v →
      d u v ≤ j - i)
    (hclose : ∀ i u, i < 8 → q i = some u → d u r ≤ 8 - i)
    {last k n : ℕ} {u : V} (hkn : k + n = 8) (hlast : last < k)
    (hu : q last = some u) :
    scan d q r u k n ≤ 8 - last := by
  induction n generalizing last k u with
  | zero =>
      simp only [Nat.add_zero] at hkn
      subst k
      simpa [scan] using hclose last u (by omega) hu
  | succ n ih =>
      cases hk : q k with
      | none =>
          simp only [scan, hk]
          apply ih (last := last) (k := k + 1) (by omega) (by omega) hu
      | some v =>
          simp only [scan, hk]
          have hedge : d u v ≤ k - last :=
            hpair last k u v hlast (by omega) hu hk
          have htail : scan d q r v (k + 1) n ≤ 8 - k :=
            ih (last := k) (k := k + 1) (by omega) (by omega) hk
          omega

private theorem exists_cycle_walk {V : Type} (d : V → V → ℕ) (q : ℕ → Option V)
    (r : V) (hq0 : q 0 = some r)
    (hpair : ∀ i j u v, i < j → j < 8 → q i = some u → q j = some v →
      d u v ≤ j - i)
    (hclose : ∀ i u, i < 8 → q i = some u → d u r ≤ 8 - i) :
    ∃ l, (∀ i v, i < 8 → q i = some v → v ∈ r :: l) ∧
      pathCost (fun u v => (d u v : ℝ)) r l r ≤ 8 := by
  let l := values q 1 7
  refine ⟨l, ?_, ?_⟩
  · intro i v hi hq
    by_cases hi0 : i = 0
    · subst i
      rw [hq0] at hq
      simp only [Option.some.injEq] at hq
      simp [hq]
    simp only [List.mem_cons]
    exact Or.inr (mem_values q (i := i) (v := v) (by omega) (by omega) hq)
  · rw [← scan_cast d q r r 1 7]
    exact_mod_cast scan_le d q r hpair hclose (by omega) (by omega) hq0

private def fromA {V : Type} (a b : Fin 4 → Option V) (i : Fin 4) : ℕ → Option V
  | 0 => a i
  | 1 => b i
  | 2 => a (i + 1)
  | 3 => b (i + 1)
  | 4 => a (i + 2)
  | 5 => b (i + 2)
  | 6 => a (i + 3)
  | 7 => b (i + 3)
  | _ => none

private def fromB {V : Type} (a b : Fin 4 → Option V) (i : Fin 4) : ℕ → Option V
  | 0 => b i
  | 1 => a (i + 1)
  | 2 => b (i + 1)
  | 3 => a (i + 2)
  | 4 => b (i + 2)
  | 5 => a (i + 3)
  | 6 => b (i + 3)
  | 7 => a i
  | _ => none

theorem eight_walk {V : Type} (d : V → V → ℕ) (a b : Fin 4 → Option V)
    (hs : ∀ u v, d u v = d v u) (hd : ∀ u, d u u = 0)
    (hm : ∀ u v, d u v ≤ 4)
    (hne : ∃ i v, a i = some v ∨ b i = some v)
    (ha : ∀ i u v, a i = some u → a (i + 1) = some v → d u v ≤ 2)
    (hb : ∀ i u v, b i = some u → b (i + 1) = some v → d u v ≤ 2)
    (hc : ∀ i j u v, a i = some u → b j = some v → d u v ≤ 3)
    (h1 : ∀ i u v, (a i = some u ∨ a (i + 1) = some u) →
      b i = some v → d u v ≤ 1) :
    ∃ r l, (∀ i v, a i = some v ∨ b i = some v → v ∈ r :: l) ∧
      pathCost (fun u v => (d u v : ℝ)) r l r ≤ 8 := by
  have hab (i : Fin 4) (u v : V) (hu : a i = some u) (hv : b i = some v) :
      d u v ≤ 1 := h1 i u v (Or.inl hu) hv
  have hbaNext (i : Fin 4) (u v : V) (hu : b i = some u)
      (hv : a (i + 1) = some v) : d u v ≤ 1 := by
    rw [hs]
    exact h1 i v u (Or.inr hv) hu
  have hba (i j : Fin 4) (u v : V) (hu : b i = some u) (hv : a j = some v) :
      d u v ≤ 3 := by
    rw [hs]
    exact hc j i v u hv hu
  have hcap (u v : V) : d u v ≤ 4 := by
    by_cases huv : u = v
    · subst v
      rw [hd]
      omega
    · exact hm u v
  obtain ⟨i, r, hai | hbi⟩ := hne
  · let q := fromA a b i
    have hiwrap : i + 3 + 1 = i := by
      fin_cases i <;> decide
    have hpair : ∀ p k u v, p < k → k < 8 → q p = some u → q k = some v →
        d u v ≤ k - p := by
      intro p k u v hpk hk hpv hkv
      have hp : p < 8 := by omega
      have hmax := hcap u v
      interval_cases p <;> interval_cases k <;>
        simp only [q, fromA] at hpv hkv <;>
        norm_num at hpk hk ⊢
      all_goals try omega
      · exact hab i u v hpv hkv
      · exact ha i u v hpv hkv
      · exact hc i (i + 1) u v hpv hkv
      · exact hbaNext i u v hpv hkv
      · exact hb i u v hpv hkv
      · exact hba i (i + 2) u v hpv hkv
      · exact hab (i + 1) u v hpv hkv
      · apply ha (i + 1) u v hpv
        simpa [add_assoc] using hkv
      · exact hc (i + 1) (i + 2) u v hpv hkv
      · apply hbaNext (i + 1) u v hpv
        simpa [add_assoc] using hkv
      · apply hb (i + 1) u v hpv
        simpa [add_assoc] using hkv
      · exact hba (i + 1) (i + 3) u v hpv hkv
      · exact hab (i + 2) u v hpv hkv
      · apply ha (i + 2) u v hpv
        simpa [add_assoc] using hkv
      · exact hc (i + 2) (i + 3) u v hpv hkv
      · apply hbaNext (i + 2) u v hpv
        simpa [add_assoc] using hkv
      · apply hb (i + 2) u v hpv
        simpa [add_assoc] using hkv
      · exact hab (i + 3) u v hpv hkv
    have hclose : ∀ p u, p < 8 → q p = some u → d u r ≤ 8 - p := by
      intro p u hp hpv
      have hmax := hcap u r
      interval_cases p <;> simp only [q, fromA] at hpv <;> norm_num at hp ⊢
      all_goals try omega
      · exact hba (i + 2) i u r hpv hai
      · apply ha (i + 3) u r hpv
        rw [hiwrap]
        exact hai
      · apply hbaNext (i + 3) u r hpv
        rw [hiwrap]
        exact hai
    have hcover : ∀ j v, a j = some v ∨ b j = some v →
        ∃ k, k < 8 ∧ q k = some v := by
      intro j v hv
      fin_cases i <;> fin_cases j <;> rcases hv with hv | hv <;>
        first
        | exact ⟨0, by omega, by simpa [q, fromA] using hv⟩
        | exact ⟨1, by omega, by simpa [q, fromA] using hv⟩
        | exact ⟨2, by omega, by simpa [q, fromA] using hv⟩
        | exact ⟨3, by omega, by simpa [q, fromA] using hv⟩
        | exact ⟨4, by omega, by simpa [q, fromA] using hv⟩
        | exact ⟨5, by omega, by simpa [q, fromA] using hv⟩
        | exact ⟨6, by omega, by simpa [q, fromA] using hv⟩
        | exact ⟨7, by omega, by simpa [q, fromA] using hv⟩
    obtain ⟨l, hmem, hcost⟩ := exists_cycle_walk d q r hai hpair hclose
    refine ⟨r, l, ?_, hcost⟩
    intro j v hv
    obtain ⟨k, hk, hq⟩ := hcover j v hv
    exact hmem k v hk hq
  · let q := fromB a b i
    have hiwrap : i + 3 + 1 = i := by
      fin_cases i <;> decide
    have hpair : ∀ p k u v, p < k → k < 8 → q p = some u → q k = some v →
        d u v ≤ k - p := by
      intro p k u v hpk hk hpv hkv
      have hp : p < 8 := by omega
      have hmax := hcap u v
      interval_cases p <;> interval_cases k <;>
        simp only [q, fromB] at hpv hkv <;>
        norm_num at hpk hk ⊢
      all_goals try omega
      · exact hbaNext i u v hpv hkv
      · exact hb i u v hpv hkv
      · exact hba i (i + 2) u v hpv hkv
      · exact hab (i + 1) u v hpv hkv
      · apply ha (i + 1) u v hpv
        simpa [add_assoc] using hkv
      · exact hc (i + 1) (i + 2) u v hpv hkv
      · apply hbaNext (i + 1) u v hpv
        simpa [add_assoc] using hkv
      · apply hb (i + 1) u v hpv
        simpa [add_assoc] using hkv
      · exact hba (i + 1) (i + 3) u v hpv hkv
      · exact hab (i + 2) u v hpv hkv
      · apply ha (i + 2) u v hpv
        simpa [add_assoc] using hkv
      · exact hc (i + 2) (i + 3) u v hpv hkv
      · apply hbaNext (i + 2) u v hpv
        simpa [add_assoc] using hkv
      · apply hb (i + 2) u v hpv
        simpa [add_assoc] using hkv
      · exact hba (i + 2) i u v hpv hkv
      · exact hab (i + 3) u v hpv hkv
      · apply ha (i + 3) u v hpv
        rw [hiwrap]
        exact hkv
      · apply hbaNext (i + 3) u v hpv
        rw [hiwrap]
        exact hkv
    have hclose : ∀ p u, p < 8 → q p = some u → d u r ≤ 8 - p := by
      intro p u hp hpv
      have hmax := hcap u r
      interval_cases p <;> simp only [q, fromB] at hpv <;> norm_num at hp ⊢
      all_goals try omega
      · exact hc (i + 3) i u r hpv hbi
      · apply hb (i + 3) u r hpv
        rw [hiwrap]
        exact hbi
      · exact hab i u r hpv hbi
    have hcover : ∀ j v, a j = some v ∨ b j = some v →
        ∃ k, k < 8 ∧ q k = some v := by
      intro j v hv
      fin_cases i <;> fin_cases j <;> rcases hv with hv | hv <;>
        first
        | exact ⟨0, by omega, by simpa [q, fromB] using hv⟩
        | exact ⟨1, by omega, by simpa [q, fromB] using hv⟩
        | exact ⟨2, by omega, by simpa [q, fromB] using hv⟩
        | exact ⟨3, by omega, by simpa [q, fromB] using hv⟩
        | exact ⟨4, by omega, by simpa [q, fromB] using hv⟩
        | exact ⟨5, by omega, by simpa [q, fromB] using hv⟩
        | exact ⟨6, by omega, by simpa [q, fromB] using hv⟩
        | exact ⟨7, by omega, by simpa [q, fromB] using hv⟩
    obtain ⟨l, hmem, hcost⟩ := exists_cycle_walk d q r hbi hpair hclose
    refine ⟨r, l, ?_, hcost⟩
    intro j v hv
    obtain ⟨k, hk, hq⟩ := hcover j v hv
    exact hmem k v hk hq

#print axioms eight_walk

end FractionalCuts
