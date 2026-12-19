import GraphBoundary
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Cycle side values on a port cycle

Even cycles alternate between selected and unselected sides.
On an odd cycle, one port has equal values on its two sides.
A cut that respects the selected sides has two or more active ports at each active site.
-/

namespace CyclePorts

open Finset RailBridge

private def altBit {k : ℕ} (b : Bool) (j : Fin k) : Bool :=
  if j.val % 2 = 0 then b else !b

private theorem altBit_ne_sub_one {k : ℕ} [NeZero k] (b : Bool) {j : Fin k} (hj : j ≠ 0) :
    altBit b j ≠ altBit b (j - 1) := by
  have hpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
  have hval : (j - 1).val = j.val - 1 := Fin.val_sub_one_of_ne_zero hj
  simp only [altBit, hval]
  split_ifs with h1 h2
  · omega
  · cases b <;> decide
  · cases b <;> decide
  · omega

private theorem val_zero_sub_one {k : ℕ} [NeZero k] (hk : 1 < k) :
    ((0 : Fin k) - 1).val = k - 1 := by
  have h1 : (1 : Fin k).val = 1 := Nat.mod_eq_of_lt hk
  have hlt : (0 : Fin k) < 1 := by
    rw [Fin.lt_def, Fin.val_zero, h1]
    omega
  rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.val_zero, h1]
  omega

private theorem altBit_zero_sub_one {k : ℕ} [NeZero k] (hk : 1 < k) (b : Bool) :
    altBit b ((0 : Fin k) - 1) = if k % 2 = 0 then !b else b := by
  rw [altBit, val_zero_sub_one hk]
  split_ifs <;> first | rfl | omega

/-- Give cycle side values that agree with the orientation bit in `M` and are different at each other port. -/
theorem cycle_alternation {V E : Type} {k : ℕ} [DecidableEq E] [NeZero k]
    (hk : 4 ≤ k) (p : (E × Bool) ≃ (V × Fin k)) (M : Finset E)
    (hM : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ M)).card = k % 2) :
    ∃ s : V × Fin k → Bool,
      (∀ v (i : Fin k), (p.symm (v, i)).1 ∈ M →
        s (v, i) = (p.symm (v, i)).2 ∧ s (v, i - 1) = (p.symm (v, i)).2) ∧
      (∀ v (i : Fin k), (p.symm (v, i)).1 ∉ M →
        s (v, i) ≠ s (v, i - 1)) := by
  let A : V → Finset (Fin k) := fun v =>
    univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ M)
  by_cases hpar : k % 2 = 0
  · refine ⟨fun x => altBit false x.2, ?_, ?_⟩
    · intro v i hi
      have hempty : A v = ∅ := card_eq_zero.mp ((hM v).trans hpar)
      have hmem : i ∈ A v := mem_filter.mpr ⟨mem_univ i, hi⟩
      rw [hempty] at hmem
      exact (not_mem_empty i hmem).elim
    · intro v i _
      by_cases hi : i = 0
      · subst hi
        dsimp only
        rw [altBit_zero_sub_one (by omega)]
        simp [altBit, hpar]
      · exact altBit_ne_sub_one false hi
  · have hodd : k % 2 = 1 := by omega
    have hne : ∀ v, (A v).Nonempty := fun v =>
      card_pos.mp (by rw [hM v, hodd]; omega)
    let i₀ : V → Fin k := fun v => (A v).min' (hne v)
    have hi₀_mem : ∀ v, i₀ v ∈ A v := fun v => min'_mem (A v) (hne v)
    have hi₀_iff : ∀ v (i : Fin k), (p.symm (v, i)).1 ∈ M ↔ i = i₀ v := by
      intro v i
      constructor
      · intro hi
        have hle : (A v).card ≤ 1 := by rw [hM v, hodd]
        exact card_le_one.mp hle i (mem_filter.mpr ⟨mem_univ i, hi⟩) (i₀ v) (hi₀_mem v)
      · rintro rfl
        exact (mem_filter.mp (hi₀_mem v)).2
    refine ⟨fun x => altBit (p.symm (x.1, i₀ x.1)).2 (x.2 - i₀ x.1), ?_, ?_⟩
    · intro v i hi
      have heq : i = i₀ v := (hi₀_iff v i).mp hi
      subst heq
      have h1 : (i₀ v - 1) - i₀ v = (0 : Fin k) - 1 := by
        rw [sub_right_comm, sub_self]
      constructor
      · simp [altBit]
      · dsimp only
        rw [h1, altBit_zero_sub_one (by omega)]
        simp [hpar]
    · intro v i hi
      have hne0 : i - i₀ v ≠ 0 := sub_ne_zero.mpr (mt (hi₀_iff v i).mpr hi)
      dsimp only
      rw [sub_right_comm]
      exact altBit_ne_sub_one (p.symm (v, i₀ v)).2 hne0

#print axioms cycle_alternation

private lemma add_one_ne_self {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin k) = 0 := by simpa using congrArg (· - i) h
  have hv := congrArg Fin.val h1
  simp [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

private lemma add_two_ne_self {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) :
    i + 1 + 1 ≠ i := by
  intro h
  have h2 : (1 : Fin k) + 1 = 0 := by simpa [add_assoc] using congrArg (· - i) h
  have hv := congrArg Fin.val h2
  have h1val : (1 : Fin k).val = 1 := by
    simp [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
  simp [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 2 < k)] at hv

private lemma sub_one_ne_self {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) : i - 1 ≠ i := by
  intro h
  have h' := congrArg (· + 1) h
  simp only [sub_add_cancel] at h'
  exact add_one_ne_self hk i h'.symm

private lemma sub_two_ne_self {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) :
    i - 1 - 1 ≠ i := by
  intro h
  have h' := congrArg (fun x => x + 1 + 1) h
  simp only [sub_add_cancel] at h'
  exact add_two_ne_self hk i h'.symm

private lemma matched_unique {V E : Type} {k : ℕ} [DecidableEq E]
    {p : (E × Bool) ≃ (V × Fin k)} {M : Finset E}
    (hM : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ M)).card = k % 2)
    {v : V} {i j : Fin k}
    (hi : (p.symm (v, i)).1 ∈ M) (hj : (p.symm (v, j)).1 ∈ M) : i = j := by
  have hcard : (univ.filter (fun t : Fin k => (p.symm (v, t)).1 ∈ M)).card ≤ 1 := by
    rw [hM v]
    omega
  exact Finset.card_le_one.mp hcard i (mem_filter.mpr ⟨mem_univ i, hi⟩)
    j (mem_filter.mpr ⟨mem_univ j, hj⟩)

private lemma step_from_matched {V E : Type} {k : ℕ} [DecidableEq E] [NeZero k]
    (hk : 4 ≤ k) {p : (E × Bool) ≃ (V × Fin k)} {M : Finset E}
    (hM : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ M)).card = k % 2)
    {s g : V × Fin k → Bool}
    (hg_side : ∀ v (i : Fin k), s (v, i) = true → g (v, i) = g (v, i + 1))
    {b : Bool} {v : V} {i : Fin k}
    (hgi : g (v, i) = b) (hiM : (p.symm (v, i)).1 ∈ M) (hsi : s (v, i) = true) :
    ∃ v' i', g (v', i') = b ∧ (p.symm (v', i')).1 ∉ M := by
  refine ⟨v, i + 1, (hg_side v i hsi).symm.trans hgi, ?_⟩
  intro hnext
  exact add_one_ne_self hk i (matched_unique hM hnext hiM)

/-- A single rail carries each color that occurs. -/
theorem exists_nonmatched_port {V E : Type} {k : ℕ} [DecidableEq E] [NeZero k]
    (hk : 4 ≤ k) (p : (E × Bool) ≃ (V × Fin k)) (M : Finset E)
    (hM : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ M)).card = k % 2)
    (s g : V × Fin k → Bool)
    (hs_mate : ∀ e ∈ M, s (p (e, false)) ≠ s (p (e, true)))
    (hg_rail : ∀ e, g (p (e, false)) = g (p (e, true)))
    (hg_side : ∀ v (i : Fin k), s (v, i) = true → g (v, i) = g (v, i + 1))
    (b : Bool) (hgb : ∃ v i, g (v, i) = b) :
    ∃ v i, g (v, i) = b ∧ (p.symm (v, i)).1 ∉ M := by
  obtain ⟨v, i, hgi⟩ := hgb
  by_cases hiM : (p.symm (v, i)).1 ∈ M
  · cases hsi : s (v, i)
    · let e := (p.symm (v, i)).1
      let c := (p.symm (v, i)).2
      let q := p (e, !c)
      have hpv : p (e, c) = (v, i) := p.apply_symm_apply (v, i)
      have hgq : g (q.1, q.2) = b := by
        have hrel : g (p (e, !c)) = g (p (e, c)) := by
          cases c
          · exact (hg_rail e).symm
          · exact hg_rail e
        simpa [q, hpv] using hrel.trans (by simpa [hpv] using hgi)
      have hsq : s (q.1, q.2) = true := by
        have hrel : s (p (e, !c)) ≠ s (p (e, c)) := by
          cases c
          · exact (hs_mate e hiM).symm
          · exact hs_mate e hiM
        have hne : s (q.1, q.2) ≠ false := by
          simpa [q, hpv, hsi] using hrel
        cases h : s (q.1, q.2) with
        | true => rfl
        | false => exact (hne h).elim
      have hqM : (p.symm (q.1, q.2)).1 ∈ M := by
        simpa [q, e] using hiM
      exact step_from_matched hk hM hg_side hgq hqM hsq
    · exact step_from_matched hk hM hg_side hgi hiM hsi
  · exact ⟨v, i, hgi, hiM⟩

/-- A site with one single rail of color `b` has a second one. -/
theorem two_nonmatched_ports {V E : Type} {k : ℕ} [DecidableEq E] [NeZero k]
    (hk : 4 ≤ k) (p : (E × Bool) ≃ (V × Fin k)) (M : Finset E)
    (hM : ∀ v, (univ.filter (fun i : Fin k => (p.symm (v, i)).1 ∈ M)).card = k % 2)
    (s g : V × Fin k → Bool)
    (hs_out : ∀ v (i : Fin k), (p.symm (v, i)).1 ∉ M → s (v, i) ≠ s (v, i - 1))
    (hs_in : ∀ v (i : Fin k), (p.symm (v, i)).1 ∈ M → s (v, i) = s (v, i - 1))
    (hg_side : ∀ v (i : Fin k), s (v, i) = true → g (v, i) = g (v, i + 1))
    (b : Bool) (v : V) (hv : ∃ i : Fin k, g (v, i) = b ∧ (p.symm (v, i)).1 ∉ M) :
    2 ≤ (univ.filter (fun i : Fin k => g (v, i) = b ∧ (p.symm (v, i)).1 ∉ M)).card := by
  obtain ⟨i, hgi, hiM⟩ := hv
  have hne : s (v, i) ≠ s (v, i - 1) := hs_out v i hiM
  have hother : ∃ j : Fin k, j ≠ i ∧ g (v, j) = b ∧ (p.symm (v, j)).1 ∉ M := by
    cases hsi : s (v, i)
    · have hs_prev : s (v, i - 1) = true := by
        cases h : s (v, i - 1) with
        | true => rfl
        | false => exact (hne (by rw [hsi, h])).elim
      have hg_prev : g (v, i - 1) = b := by
        have hstep := hg_side v (i - 1) hs_prev
        rw [sub_add_cancel] at hstep
        exact hstep.trans hgi
      by_cases h1 : (p.symm (v, i - 1)).1 ∈ M
      · have hs_prev2 : s (v, i - 1 - 1) = true := (hs_in v (i - 1) h1).symm.trans hs_prev
        have hg_prev2 : g (v, i - 1 - 1) = b := by
          have hstep := hg_side v (i - 1 - 1) hs_prev2
          rw [sub_add_cancel] at hstep
          exact hstep.trans hg_prev
        refine ⟨i - 1 - 1, sub_two_ne_self hk i, hg_prev2, ?_⟩
        intro h2
        exact sub_one_ne_self hk (i - 1) (matched_unique hM h2 h1)
      · exact ⟨i - 1, sub_one_ne_self hk i, hg_prev, h1⟩
    · have hg_next : g (v, i + 1) = b := (hg_side v i hsi).symm.trans hgi
      by_cases h1 : (p.symm (v, i + 1)).1 ∈ M
      · have hs_next : s (v, i + 1) = true := by
          have heq := hs_in v (i + 1) h1
          rw [add_sub_cancel_right] at heq
          exact heq.trans hsi
        have hg_next2 : g (v, i + 1 + 1) = b := (hg_side v (i + 1) hs_next).symm.trans hg_next
        refine ⟨i + 1 + 1, add_two_ne_self hk i, hg_next2, ?_⟩
        intro h2
        exact add_one_ne_self hk (i + 1) (matched_unique hM h2 h1)
      · exact ⟨i + 1, add_one_ne_self hk i, hg_next, h1⟩
  obtain ⟨j, hji, hgj, hjM⟩ := hother
  exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hgi,hiM⟩,
    j,mem_filter.mpr ⟨mem_univ _,hgj,hjM⟩,hji.symm⟩

#print axioms exists_nonmatched_port
#print axioms two_nonmatched_ports

end CyclePorts
