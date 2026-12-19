import PortArcs

/-!
# Connectivity of walks with omitted arcs

Each walk from an omission structure connects all vertices.
-/

namespace PortArcs

open FundamentalMatch Finset

/-- A coloring that is constant on each positive edge of the walk is constant on all vertices. -/
theorem Omission.connected {V : Type} [Fintype V] [DecidableEq V] {R : Equiv.Perm V}
    {M : V → V} {B : Finset V} {s : V → Bool} (h : Omission R M B s) (hB : Core R M B)
    (g : V → Bool) (hg : ∀ i j, 0 < walk R M B s i j → g i = g j) : GloballyConstant g := by
  classical
  have hside : ∀ i, s i = false → g i = g (R i) := by
    intro i hi
    apply hg i (R i)
    simp [walk, hi]
  have hrail : ∀ i, 0 < copies R M B s i → g i = g (M i) := by
    intro i hi
    apply hg i (M i)
    have hle : copies R M B s i ≤ walk R M B s i (M i) := by
      simp only [walk, ↓reduceIte]
      omega
    omega
  have hcycle : ∀ u v, R.SameCycle u v → s u = false → s v = false → g u = g v := by
    intro u v huv hsu hsv
    by_cases hstart : ∃ x, R.SameCycle u x ∧ s (R.symm x) = false ∧ s x = true
    · obtain ⟨x, hux, hx0, hx1⟩ := hstart
      have hreach : ∀ k : ℕ, ∀ w : V, s w = false → (R ^ k) w = x → g w = g x := by
        intro k
        induction k with
        | zero =>
          intro w _ hw
          simpa using congrArg g hw
        | succ k ih =>
          intro w hsw hw
          have hw' : (R ^ k) (R w) = x := by
            simpa [pow_succ, Equiv.Perm.mul_apply] using hw
          have hgw : g w = g (R w) := hside w hsw
          cases hRw : s (R w) with
          | false => exact hgw.trans (ih (R w) hRw hw')
          | true =>
            have hsc : R.SameCycle (R w) x := by
              refine ⟨(k : ℤ), ?_⟩
              simpa [zpow_natCast] using hw'
            have heq : R w = x :=
              h.start (R w) x hsc (by simpa using hsw) hRw hx0 hx1
            simpa [heq] using hgw
      obtain ⟨k1, hk1⟩ := hux.exists_nat_pow_eq
      obtain ⟨k2, hk2⟩ := (huv.symm.trans hux).exists_nat_pow_eq
      exact (hreach k1 u hsu hk1).trans (hreach k2 v hsv hk2).symm
    · have hnostart : ∀ y, R.SameCycle u y → s (R.symm y) = false → s y = false := by
        intro y huy hsy
        cases hy : s y with
        | false => rfl
        | true => exact (hstart ⟨y, huy, hsy, hy⟩).elim
      have hwalk : ∀ k : ℕ, s ((R ^ k) u) = false ∧ g u = g ((R ^ k) u) := by
        intro k
        induction k with
        | zero => exact ⟨hsu, rfl⟩
        | succ k ih =>
          have hstep : (R ^ (k + 1)) u = R ((R ^ k) u) := by
            simp [pow_succ', Equiv.Perm.mul_apply]
          rw [hstep]
          refine ⟨?_, ih.2.trans (hside ((R ^ k) u) ih.1)⟩
          apply hnostart (R ((R ^ k) u))
          · refine ⟨((k + 1 : ℕ) : ℤ), ?_⟩
            simpa [zpow_natCast] using hstep
          · simpa using ih.1
      obtain ⟨k, hk⟩ := huv.exists_nat_pow_eq
      simpa [hk] using (hwalk k).2
  let g' : V → Bool := fun i ↦ decide (∃ j, R.SameCycle i j ∧ s j = false ∧ g j = true)
  have hg'_inv : Invariant R g' := by
    intro i
    have hRi : R.SameCycle i (R i) := ⟨1, by simp⟩
    have hiff : (∃ j, R.SameCycle (R i) j ∧ s j = false ∧ g j = true) ↔
        (∃ j, R.SameCycle i j ∧ s j = false ∧ g j = true) := by
      constructor <;> rintro ⟨j, hij, hsj, hgj⟩
      · exact ⟨j, hRi.trans hij, hsj, hgj⟩
      · exact ⟨j, hRi.symm.trans hij, hsj, hgj⟩
    simp only [g', decide_eq_decide]
    exact hiff
  have hactive : ∀ i, (s (R.symm i) = false ∨ s i = false) → g' i = g i := by
    intro i hi
    have hex : ∃ u, R.SameCycle i u ∧ s u = false ∧ g u = g i := by
      rcases hi with hsi | hsi
      · exact ⟨R.symm i, ⟨-1, by simp [Equiv.Perm.inv_def]⟩, hsi,
          by simpa using hside (R.symm i) hsi⟩
      · exact ⟨i, Equiv.Perm.SameCycle.refl R i, hsi, rfl⟩
    obtain ⟨u, hiu, hsu, hgu⟩ := hex
    cases hgi : g i with
    | true =>
      simp only [g', decide_eq_true_eq]
      exact ⟨u, hiu, hsu, hgu.trans hgi⟩
    | false =>
      simp only [g', decide_eq_false_iff_not]
      rintro ⟨j, hij, hsj, hgj⟩
      have heq : g u = g j := hcycle u j (hiu.symm.trans hij) hsu hsj
      rw [hgu, hgi, hgj] at heq
      exact Bool.noConfusion heq
  have hg'_B : ∀ i ∈ B, g' i = g' (M i) := by
    intro i hi
    have hMi : M i ∈ B := (hB.paired i).mp hi
    have hci : 0 < copies R M B s i := by
      simp only [copies, hi, ↓reduceIte]
      split_ifs <;> omega
    rw [hactive i (h.marked i hi), hactive (M i) (h.marked (M i) hMi)]
    exact hrail i hci
  have hg'_const : GloballyConstant g' := hB.connected g' hg'_inv hg'_B
  have hagree : ∀ i, g i = g' i := by
    intro i
    by_cases hi : s (R.symm i) = false ∨ s i = false
    · exact (hactive i hi).symm
    · push_neg at hi
      have hsi : s i = true := by cases h1 : s i <;> simp_all
      have hiB : i ∉ B := fun hmem ↦ (h.marked i hmem).elim hi.1 hi.2
      have hMactive : s (M i) = false := by
        rcases (h.other i hiB).2 with h1 | h2
        · exact (hi.2 h1).elim
        · exact h2
      have hci : 0 < copies R M B s i := by
        simp [copies, hiB, hsi]
      calc
        g i = g (M i) := hrail i hci
        _ = g' (M i) := (hactive (M i) (Or.inr hMactive)).symm
        _ = g' i := hg'_const (M i) i
  intro p q
  rw [hagree p, hagree q]
  exact hg'_const p q

#print axioms Omission.connected

end PortArcs
