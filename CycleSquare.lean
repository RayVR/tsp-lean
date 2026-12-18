import ConnectedLayers
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Decomposition of two Hamilton cycles and one square

For an odd order, the square has one orbit.
For an even order, exchange two edges to connect its two orbits.
An adjacent transposition in the initial cycle restores the edge counts.
-/

namespace FractionalCuts

open Equiv Finset Function Set TourCertificate

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The edge indicator is symmetric in the named endpoints. -/
theorem edgeUse_comm (a b i j : V) : edgeUse a b i j = edgeUse b a i j := by
  simp only [edgeUse]
  omega

omit [Fintype V] in
/-- The edge indicator is symmetric in the tested endpoints. -/
theorem edgeUse_right_comm (a b i j : V) : edgeUse a b i j = edgeUse a b j i := by
  have h1 : (i = a ∧ j = b) ↔ (j = b ∧ i = a) := and_comm
  have h2 : (i = b ∧ j = a) ↔ (j = a ∧ i = b) := and_comm
  simp only [edgeUse]
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  omega

omit [Fintype V] in
/-- The indicator is symmetric in the named edge and the tested edge. -/
theorem edgeUse_transpose (a b i j : V) : edgeUse a b i j = edgeUse i j a b := by
  have h1 : (i = a ∧ j = b) ↔ (a = i ∧ b = j) := by
    constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h.symm, k.symm⟩
  have h2 : (i = b ∧ j = a) ↔ (a = j ∧ b = i) := by
    constructor <;> rintro ⟨h, k⟩ <;> exact ⟨k.symm, h.symm⟩
  simp only [edgeUse]
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

omit [Fintype V] in
/-- Swapping two permutation tails preserves all other undirected edge counts. -/
theorem permEdge_mul_swap (P : Equiv.Perm V) {a b : V} (hab : a ≠ b) (i j : V) :
    permEdge (P * Equiv.swap a b) i j + edgeUse a (P a) i j + edgeUse b (P b) i j =
      permEdge P i j + edgeUse a (P b) i j + edgeUse b (P a) i j := by
  have hpab : P a ≠ P b := P.injective.ne hab
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    subst_vars <;>
    simp_all [permEdge, edgeUse, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne]
  all_goals (simp only [eq_comm]; omega)

omit [Fintype V] in
private theorem conjugate_chain_edges (P : Equiv.Perm V) {a b c d : V}
    (hab : P a = b) (hbc : P b = c) (hcd : P c = d)
    (hbcne : b ≠ c) (hacne : a ≠ c) (i j : V) :
    permEdge (Equiv.swap b c * P * Equiv.swap b c) i j +
        edgeUse a b i j + edgeUse c d i j =
      permEdge P i j + edgeUse a c i j + edgeUse b d i j := by
  have habne : a ≠ b := by
    intro h
    apply hbcne
    rw [← hab, ← hbc, h]
  let R := P * Equiv.swap b c
  have hRa : R a = b := by
    simp [R, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne habne hacne, hab]
  have hRb : R b = d := by simp [R, Equiv.Perm.mul_apply, hcd]
  have hRc : R c = c := by simp [R, Equiv.Perm.mul_apply, hbc]
  have hconj : Equiv.swap b c * P * Equiv.swap b c = R * Equiv.swap a c := by
    rw [mul_assoc]
    symm
    calc
      R * Equiv.swap a c = Equiv.swap (R a) (R c) * R :=
        mul_swap_eq_swap_mul R a c
      _ = Equiv.swap b c * R := by rw [hRa, hRc]
      _ = Equiv.swap b c * (P * Equiv.swap b c) := rfl
  have hright := permEdge_mul_swap P hbcne i j
  have hleft := permEdge_mul_swap R hacne i j
  rw [hRc, ← hconj, hRa] at hleft
  rw [hbc, hcd] at hright
  have hatom : edgeUse c b i j = edgeUse b c i j := by
    simp only [edgeUse]
    by_cases hib : i = b <;> by_cases hic : i = c <;>
      by_cases hjb : j = b <;> by_cases hjc : j = c <;> simp_all
  have hleft' :
      permEdge (Equiv.swap b c * P * Equiv.swap b c) i j +
          edgeUse a b i j + edgeUse c c i j =
        permEdge R i j + edgeUse a c i j + edgeUse b c i j := by
    simpa only [hatom] using hleft
  clear hleft hatom
  have hsum :
      (permEdge (Equiv.swap b c * P * Equiv.swap b c) i j + edgeUse a b i j +
          edgeUse c d i j) + (edgeUse c c i j + edgeUse b c i j) =
        (permEdge P i j + edgeUse a c i j + edgeUse b d i j) +
          (edgeUse c c i j + edgeUse b c i j) := by
    calc
    (permEdge (Equiv.swap b c * P * Equiv.swap b c) i j + edgeUse a b i j +
          edgeUse c d i j) + (edgeUse c c i j + edgeUse b c i j) =
        (permEdge (Equiv.swap b c * P * Equiv.swap b c) i j + edgeUse a b i j +
          edgeUse c c i j) + (edgeUse b c i j + edgeUse c d i j) := by ac_rfl
    _ = (permEdge R i j + edgeUse a c i j + edgeUse b c i j) +
          (edgeUse b c i j + edgeUse c d i j) := by rw [hleft']
    _ = (edgeUse a c i j + edgeUse b c i j) +
          (permEdge R i j + edgeUse b c i j + edgeUse c d i j) := by ac_rfl
    _ = (edgeUse a c i j + edgeUse b c i j) +
          (permEdge P i j + edgeUse b d i j + edgeUse c c i j) := by rw [hright]
      _ = (permEdge P i j + edgeUse a c i j + edgeUse b d i j) +
            (edgeUse c c i j + edgeUse b c i j) := by ac_rfl
  exact Nat.add_right_cancel hsum

omit [Fintype V] in
@[simp] theorem permEdge_inv (P : Equiv.Perm V) (i j : V) :
    permEdge P⁻¹ i j = permEdge P i j := by
  have e1 : P⁻¹ i = j ↔ P j = i :=
    (EquivLike.inv_apply_eq_iff_eq_apply (e := P) (b := i) (a := j)).trans eq_comm
  have e2 : P⁻¹ j = i ↔ P i = j :=
    (EquivLike.inv_apply_eq_iff_eq_apply (e := P) (b := j) (a := i)).trans eq_comm
  have h1 : (if P⁻¹ i = j then 1 else 0) = (if P j = i then 1 else 0) :=
    if_congr e1 rfl rfl
  have h2 : (if P⁻¹ j = i then 1 else 0) = (if P i = j then 1 else 0) :=
    if_congr e2 rfl rfl
  simp only [permEdge, h1, h2]
  omega

omit [Fintype V] in
/-- The permutations agree until the first point of the transposition. -/
theorem pow_mul_swap_eq (P : Equiv.Perm V) (a b x : V) :
    ∀ k : ℕ, (∀ j < k, (P ^ j) x ≠ a ∧ (P ^ j) x ≠ b) →
      ((P * Equiv.swap a b) ^ k) x = (P ^ k) x
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := pow_mul_swap_eq P a b x k (fun j hj => hk j (Nat.lt_succ_of_lt hj))
    have hne := hk k (Nat.lt_succ_self k)
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, pow_succ', Equiv.Perm.mul_apply]

private lemma sameCycle_mul_swap_right (P : Equiv.Perm V) {a b : V}
    (hne : ¬ P.SameCycle a b) : (P * Equiv.swap a b).SameCycle a b := by
  have hsc : P.SameCycle (P b) b :=
    Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  have hex : ∃ n : ℕ, (P ^ n) (P b) = b := hsc.exists_nat_pow_eq
  let m := Nat.find hex
  have hm : (P ^ m) (P b) = b := Nat.find_spec hex
  have hpow : ((P * Equiv.swap a b) ^ m) (P b) = (P ^ m) (P b) := by
    refine pow_mul_swap_eq P a b (P b) m fun j hj => ⟨?_, Nat.find_min hex hj⟩
    intro heq
    apply hne
    have hba : P.SameCycle b a := by
      rw [← heq]
      exact Equiv.Perm.sameCycle_pow_right.mpr
        (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
    exact hba.symm
  refine ⟨(m + 1 : ℕ), ?_⟩
  rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, hpow, hm]

private lemma sameCycle_mul_swap_of_sameCycle (P : Equiv.Perm V) {a b x : V}
    (hne : ¬ P.SameCycle a b) (hx : P.SameCycle a x) :
    (P * Equiv.swap a b).SameCycle a x := by
  have hsc : P.SameCycle (P a) x := Equiv.Perm.sameCycle_apply_left.mpr hx
  have hex : ∃ n : ℕ, (P ^ n) (P a) = x := hsc.exists_nat_pow_eq
  let k := Nat.find hex
  have hk : (P ^ k) (P a) = x := Nat.find_spec hex
  have hpow : ((P * Equiv.swap a b) ^ k) (P a) = (P ^ k) (P a) := by
    refine pow_mul_swap_eq P a b (P a) k fun j hj => ⟨?_, ?_⟩
    · intro hj1
      have hmin : (P ^ (k - (j + 1))) (P a) ≠ x := Nat.find_min hex (by omega)
      apply hmin
      have hfix : (P ^ (j + 1)) (P a) = P a := by
        rw [pow_succ', Equiv.Perm.mul_apply, hj1]
      calc
        (P ^ (k - (j + 1))) (P a) =
            (P ^ (k - (j + 1))) ((P ^ (j + 1)) (P a)) := by rw [hfix]
        _ = (P ^ (k - (j + 1) + (j + 1))) (P a) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
        _ = (P ^ k) (P a) := by rw [Nat.sub_add_cancel (by omega)]
        _ = x := hk
    · intro hj2
      apply hne
      rw [← hj2]
      exact Equiv.Perm.sameCycle_pow_right.mpr
        (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
  have hbx : (P * Equiv.swap a b).SameCycle b x := by
    refine ⟨(k + 1 : ℕ), ?_⟩
    rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, hpow, hk]
  exact (sameCycle_mul_swap_right P hne).trans hbx

/-- A swap between two permutation cycles joins them into one cycle. -/
theorem merge_two_cycles (P : Equiv.Perm V) {a b : V}
    (hne : ¬ P.SameCycle a b)
    (hcover : ∀ x, P.SameCycle a x ∨ P.SameCycle b x) :
    (P * Equiv.swap a b).IsCycleOn Set.univ := by
  refine ⟨Function.Bijective.bijOn_univ (P * Equiv.swap a b).bijective, ?_⟩
  intro x _ y _
  have ha (z : V) : (P * Equiv.swap a b).SameCycle a z := by
    rcases hcover z with hz | hz
    · exact sameCycle_mul_swap_of_sameCycle P hne hz
    · have hab := sameCycle_mul_swap_right P hne
      have hbz := sameCycle_mul_swap_of_sameCycle P (a := b) (b := a)
        (fun h => hne h.symm) hz
      have hbz' : (P * Equiv.swap a b).SameCycle b z := by
        simpa [Equiv.swap_comm] using hbz
      exact hab.trans hbz'
  exact (ha x).symm.trans (ha y)

omit [DecidableEq V] in
/-- The square of an even Hamilton cycle has the two parity cycles. -/
theorem cycleSquare_two_cycles {P : Equiv.Perm V}
    (heven : Even (Fintype.card V)) (hP : P.IsCycleOn Set.univ) (r : V) :
    (¬ (P ^ 2).SameCycle r (P r)) ∧
      ∀ x, (P ^ 2).SameCycle r x ∨ (P ^ 2).SameCycle (P r) x := by
  have hPf : P.IsCycleOn (Finset.univ : Finset V) := by
    simpa only [Finset.coe_univ] using hP
  constructor
  · intro hsame
    obtain ⟨m, hm⟩ := hsame.exists_nat_pow_eq
    have heq : (P ^ (2 * m)) r = (P ^ 1) r := by
      simpa [pow_mul] using hm
    have hmod : 2 * m ≡ 1 [MOD Fintype.card V] :=
      (hPf.pow_apply_eq_pow_apply (a := r) (by simp)).mp heq
    have hmod2 : 2 * m ≡ 1 [MOD 2] :=
      hmod.of_dvd (even_iff_two_dvd.mp heven)
    norm_num [Nat.ModEq] at hmod2
  · intro x
    obtain ⟨k, _, hk⟩ := hPf.exists_pow_eq (a := r) (b := x) (by simp) (by simp)
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · left
      refine ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast, ← pow_mul]
      simpa [hm, mul_comm] using hk
    · right
      refine ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast, ← pow_mul]
      calc
        (P ^ (2 * m)) (P r) = (P ^ (2 * m + 1)) r := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        _ = x := by rw [← hm]; exact hk

/-- Use the opposite orientation on the second of two permutation orbits. -/
noncomputable def reverseSecondOrbit (R : Equiv.Perm V) (a c : V) : Equiv.Perm V :=
  R.cycleOf a * (R.cycleOf c)⁻¹

/-- The two orbits retain opposite orientations. -/
theorem reverseSecondOrbit_apply {R : Equiv.Perm V} {a c z : V}
    (hsep : ¬ R.SameCycle a c)
    (hcover : ∀ w, R.SameCycle a w ∨ R.SameCycle c w) :
    reverseSecondOrbit R a c z = if R.SameCycle a z then R z else R⁻¹ z := by
  classical
  let A := R.cycleOf a
  let B := R.cycleOf c
  by_cases hz : R.SameCycle a z
  · have hcz : ¬ R.SameCycle c z := fun h => hsep (hz.trans h.symm)
    have hB : B z = z := Equiv.Perm.cycleOf_apply_of_not_sameCycle hcz
    have hBinv : B⁻¹ z = z := by
      apply B.injective
      simp [hB]
    simp only [reverseSecondOrbit, A, B, Equiv.Perm.mul_apply, hBinv,
      hz.cycleOf_apply, if_pos hz]
  · have hcz := (hcover z).resolve_left hz
    have hA : A z = z := Equiv.Perm.cycleOf_apply_of_not_sameCycle hz
    have hprev : R.SameCycle c (R⁻¹ z) := by
      rw [Equiv.Perm.sameCycle_inv_apply_right]
      exact hcz
    have hBprev : B (R⁻¹ z) = z := by
      rw [hprev.cycleOf_apply, Equiv.Perm.apply_inv_self]
    have hBinv : B⁻¹ z = R⁻¹ z := by
      apply B.injective
      simpa using hBprev.symm
    have hAprev : A (R⁻¹ z) = R⁻¹ z := by
      apply Equiv.Perm.cycleOf_apply_of_not_sameCycle
      intro h
      apply hz
      rw [Equiv.Perm.sameCycle_inv_apply_right] at h
      exact h
    simp only [reverseSecondOrbit, A, B, Equiv.Perm.mul_apply, hBinv, hAprev, if_neg hz]

/-- Reversing one of two orbits preserves all undirected edge counts. -/
theorem reverseSecondOrbit_permEdge {R : Equiv.Perm V} {a c : V}
    (hsep : ¬ R.SameCycle a c)
    (hcover : ∀ z, R.SameCycle a z ∨ R.SameCycle c z) (i j : V) :
    permEdge (reverseSecondOrbit R a c) i j = permEdge R i j := by
  by_cases hi : R.SameCycle a i <;> by_cases hj : R.SameCycle a j
  · simp only [permEdge]
    rw [reverseSecondOrbit_apply hsep hcover, if_pos hi,
      reverseSecondOrbit_apply hsep hcover, if_pos hj]
  · have hij : R i ≠ j := by
      intro h
      apply hj
      exact hi.trans ⟨(1 : ℤ), by simpa using h⟩
    have hji : R j ≠ i := by
      intro h
      apply hj
      have hsc : R.SameCycle j i := ⟨(1 : ℤ), by simpa using h⟩
      exact hi.trans hsc.symm
    have hinvji : R⁻¹ j ≠ i := by
      intro h
      apply hij
      exact (congrArg R h).symm.trans (R.apply_inv_self j)
    have hinvij : R⁻¹ i ≠ j := by
      intro h
      apply hji
      exact (congrArg R h).symm.trans (R.apply_inv_self i)
    simp only [permEdge]
    rw [reverseSecondOrbit_apply hsep hcover, if_pos hi,
      reverseSecondOrbit_apply hsep hcover, if_neg hj]
    simp [hij, hji, hinvji, hinvij]
  · have hij : R i ≠ j := by
      intro h
      apply hi
      have hsc : R.SameCycle i j := ⟨(1 : ℤ), by simpa using h⟩
      exact hj.trans hsc.symm
    have hji : R j ≠ i := by
      intro h
      apply hi
      exact hj.trans ⟨(1 : ℤ), by simpa using h⟩
    have hinvji : R⁻¹ j ≠ i := by
      intro h
      apply hij
      exact (congrArg R h).symm.trans (R.apply_inv_self j)
    have hinvij : R⁻¹ i ≠ j := by
      intro h
      apply hji
      exact (congrArg R h).symm.trans (R.apply_inv_self i)
    simp only [permEdge]
    rw [reverseSecondOrbit_apply hsep hcover, if_neg hi,
      reverseSecondOrbit_apply hsep hcover, if_pos hj]
    simp [hij, hji, hinvji, hinvij]
  · simp only [permEdge]
    rw [reverseSecondOrbit_apply hsep hcover, if_neg hi,
      reverseSecondOrbit_apply hsep hcover, if_neg hj]
    exact permEdge_inv R i j

/-- Orbit reversal preserves the same two orbit classes. -/
theorem reverseSecondOrbit_cycles {R : Equiv.Perm V} {a c : V}
    (hsep : ¬ R.SameCycle a c)
    (hcover : ∀ z, R.SameCycle a z ∨ R.SameCycle c z) :
    ∀ z, (reverseSecondOrbit R a c).SameCycle a z ∨
      (reverseSecondOrbit R a c).SameCycle c z := by
  intro z
  rcases hcover z with hz | hz
  · left
    obtain ⟨n, hn⟩ := hz.exists_nat_pow_eq
    refine ⟨(n : ℕ), ?_⟩
    rw [zpow_natCast]
    have hpow : ∀ m : ℕ, (reverseSecondOrbit R a c ^ m) a = (R ^ m) a := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
          calc
            (reverseSecondOrbit R a c ^ (m + 1)) a =
                reverseSecondOrbit R a c ((reverseSecondOrbit R a c ^ m) a) := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            _ = reverseSecondOrbit R a c ((R ^ m) a) := congrArg _ ih
            _ = R ((R ^ m) a) := by
              have hs : R.SameCycle a ((R ^ m) a) :=
                ⟨(m : ℤ), by rw [zpow_natCast]⟩
              rw [reverseSecondOrbit_apply hsep hcover, if_pos hs]
            _ = (R ^ (m + 1)) a := by
              exact congrArg (fun Q : Equiv.Perm V => Q a) (pow_succ' R m).symm
    exact (hpow n).trans hn
  · right
    have hzInv : R⁻¹.SameCycle c z := by
      simpa only [Equiv.Perm.sameCycle_inv] using hz
    obtain ⟨n, hn⟩ := hzInv.exists_nat_pow_eq
    refine ⟨(n : ℕ), ?_⟩
    rw [zpow_natCast]
    have hpow : ∀ m : ℕ, (reverseSecondOrbit R a c ^ m) c = (R⁻¹ ^ m) c := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
          have hcInv : R⁻¹.SameCycle c ((R⁻¹ ^ m) c) :=
            ⟨(m : ℤ), by simp⟩
          have hc : R.SameCycle c ((R⁻¹ ^ m) c) := by
            simpa only [Equiv.Perm.sameCycle_inv] using hcInv
          calc
            (reverseSecondOrbit R a c ^ (m + 1)) c =
                reverseSecondOrbit R a c ((reverseSecondOrbit R a c ^ m) c) := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            _ = reverseSecondOrbit R a c ((R⁻¹ ^ m) c) := congrArg _ ih
            _ = R⁻¹ ((R⁻¹ ^ m) c) := by
              rw [reverseSecondOrbit_apply hsep hcover,
                if_neg (fun ha => hsep (ha.trans hc.symm))]
            _ = (R⁻¹ ^ (m + 1)) c := by
              exact congrArg (fun Q : Equiv.Perm V => Q c) (pow_succ' R⁻¹ m).symm
    exact (hpow n).trans hn

/-- The two selected orbits stay disjoint after reversal. -/
theorem reverseSecondOrbit_separate {R : Equiv.Perm V} {a c : V}
    (hsep : ¬ R.SameCycle a c)
    (hcover : ∀ z, R.SameCycle a z ∨ R.SameCycle c z) :
    ¬ (reverseSecondOrbit R a c).SameCycle a c := by
  intro hsame
  obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
  have hpow : ∀ m : ℕ, (reverseSecondOrbit R a c ^ m) a = (R ^ m) a := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        calc
          (reverseSecondOrbit R a c ^ (m + 1)) a =
              reverseSecondOrbit R a c ((reverseSecondOrbit R a c ^ m) a) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          _ = reverseSecondOrbit R a c ((R ^ m) a) := congrArg _ ih
          _ = R ((R ^ m) a) := by
            have hs : R.SameCycle a ((R ^ m) a) :=
              ⟨(m : ℤ), by rw [zpow_natCast]⟩
            rw [reverseSecondOrbit_apply hsep hcover, if_pos hs]
          _ = (R ^ (m + 1)) a := by
            exact congrArg (fun Q : Equiv.Perm V => Q a) (pow_succ' R m).symm
  apply hsep
  exact ⟨(n : ℕ), (hpow n).symm.trans hn⟩

omit [DecidableEq V] in
private theorem cycle_powers_ne {P : Equiv.Perm V} (hP : P.IsCycleOn Set.univ)
    (r : V) {a b : ℕ} (ha : a < Fintype.card V) (hb : b < Fintype.card V)
    (hab : a ≠ b) : (P ^ a) r ≠ (P ^ b) r := by
  have hPf : P.IsCycleOn (Finset.univ : Finset V) := by
    simpa only [Finset.coe_univ] using hP
  intro h
  have hmod := (hPf.pow_apply_eq_pow_apply (a := r) (by simp)).mp h
  rw [Nat.ModEq, Finset.card_univ, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hab hmod

/-- The edge switch joins the two reversed square cycles. -/
theorem joinedSquareCycle {P : Equiv.Perm V}
    (heven : Even (Fintype.card V)) (hP : P.IsCycleOn Set.univ) (r : V) :
    (reverseSecondOrbit (P ^ 2) r (P r) * Equiv.swap r ((P ^ 3) r)).IsCycleOn Set.univ := by
  obtain ⟨hsep, hcover⟩ := cycleSquare_two_cycles heven hP r
  let Q := reverseSecondOrbit (P ^ 2) r (P r)
  have hsecond : (P ^ 2).SameCycle (P r) ((P ^ 3) r) := by
    refine ⟨(1 : ℤ), ?_⟩
    change P (P (P r)) = P (P (P r))
    rfl
  have hnotfirst : ¬ (P ^ 2).SameCycle r ((P ^ 3) r) := fun h =>
    hsep (h.trans hsecond.symm)
  have hQapply : Q ((P ^ 3) r) = P r := by
    rw [reverseSecondOrbit_apply hsep hcover, if_neg hnotfirst]
    apply (P ^ 2).injective
    rw [Equiv.Perm.apply_inv_self]
    change P (P (P r)) = P (P (P r))
    rfl
  have hQsecond : Q.SameCycle (P r) ((P ^ 3) r) := by
    rw [← hQapply]
    exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  have hQsep : ¬ Q.SameCycle r ((P ^ 3) r) := by
    intro h
    exact reverseSecondOrbit_separate hsep hcover (h.trans hQsecond.symm)
  apply merge_two_cycles Q hQsep
  intro x
  rcases reverseSecondOrbit_cycles hsep hcover x with hx | hx
  · exact Or.inl hx
  · exact Or.inr (hQsecond.symm.trans hx)

private theorem even_switch_edge_balance {P : Equiv.Perm V}
    (hn : 3 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hP : P.IsCycleOn Set.univ) (r i j : V) :
    permEdge (Equiv.swap (P r) ((P ^ 2) r) * P *
        Equiv.swap (P r) ((P ^ 2) r)) i j +
      permEdge (reverseSecondOrbit (P ^ 2) r (P r) * Equiv.swap r ((P ^ 3) r)) i j =
      permEdge P i j + permEdge (P ^ 2) i j := by
  have hn4 : 4 ≤ Fintype.card V := by
    obtain ⟨k, hk⟩ := heven
    omega
  let a := r
  let b := P r
  let c := (P ^ 2) r
  let d := (P ^ 3) r
  have hab : P a = b := rfl
  have hbc : P b = c := by
    change P (P r) = P (P r)
    rfl
  have hcd : P c = d := by
    change P (P (P r)) = P (P (P r))
    rfl
  have hbcne : b ≠ c := by
    change (P ^ 1) r ≠ (P ^ 2) r
    exact cycle_powers_ne hP r (by omega) (by omega) (by omega)
  have hacne : a ≠ c := by
    change (P ^ 0) r ≠ (P ^ 2) r
    exact cycle_powers_ne hP r (by omega) (by omega) (by omega)
  have hadne : a ≠ d := by
    change (P ^ 0) r ≠ (P ^ 3) r
    exact cycle_powers_ne hP r (by omega) (by omega) (by omega)
  obtain ⟨hsep, hcover⟩ := cycleSquare_two_cycles heven hP r
  let Q := reverseSecondOrbit (P ^ 2) r (P r)
  have hQa : Q a = c := by
    rw [reverseSecondOrbit_apply hsep hcover, if_pos Equiv.Perm.SameCycle.rfl]
  have hsecond : (P ^ 2).SameCycle (P r) d := by
    refine ⟨(1 : ℤ), ?_⟩
    change P (P (P r)) = P (P (P r))
    rfl
  have hnotfirst : ¬ (P ^ 2).SameCycle r d := fun h => hsep (h.trans hsecond.symm)
  have hQd : Q d = b := by
    rw [reverseSecondOrbit_apply hsep hcover, if_neg hnotfirst]
    apply (P ^ 2).injective
    rw [Equiv.Perm.apply_inv_self]
    change P (P (P r)) = P (P (P r))
    rfl
  have hconj := conjugate_chain_edges P hab hbc hcd hbcne hacne i j
  have hjoin := permEdge_mul_swap Q hadne i j
  rw [hQa, hQd] at hjoin
  rw [edgeUse_comm d b i j, edgeUse_comm d c i j] at hjoin
  have hQedge := reverseSecondOrbit_permEdge hsep hcover i j
  change permEdge Q i j = permEdge (P ^ 2) i j at hQedge
  dsimp [Q, a, b, c, d] at hconj hjoin hQedge
  omega

omit [Fintype V] in
/-- A transposition of adjacent vertices preserves a Hamilton cycle. -/
theorem swappedCycle {P : Equiv.Perm V} (hP : P.IsCycleOn Set.univ) (r : V) :
    (Equiv.swap (P r) ((P ^ 2) r) * P *
      Equiv.swap (P r) ((P ^ 2) r)).IsCycleOn Set.univ := by
  have h := hP.conj (g := Equiv.swap (P r) ((P ^ 2) r))
  rw [Set.image_univ_of_surjective (Equiv.swap (P r) ((P ^ 2) r)).surjective] at h
  simpa only [Equiv.swap_inv] using h

/-- Even Hamilton cycles give the required three-layer packing. -/
theorem cycleSquare_packing_of_even {P : Equiv.Perm V}
    (hn : 3 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hP : P.IsCycleOn Set.univ) :
    ∃ C : Fin 3 → Equiv.Perm V,
      (∀ s, (C s).IsCycleOn Set.univ) ∧
      ∀ i j, (∑ s, permEdge (C s) i j) =
        2 * permEdge P i j + permEdge (P ^ 2) i j := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r : V := Classical.choice inferInstance
  let C : Fin 3 → Equiv.Perm V := ![
    P,
    Equiv.swap (P r) ((P ^ 2) r) * P * Equiv.swap (P r) ((P ^ 2) r),
    reverseSecondOrbit (P ^ 2) r (P r) * Equiv.swap r ((P ^ 3) r)]
  refine ⟨C, ?_, ?_⟩
  · intro s
    fin_cases s
    · exact hP
    · exact swappedCycle hP r
    · exact joinedSquareCycle heven hP r
  · intro i j
    have hbalance := even_switch_edge_balance hn heven hP r i j
    rw [Fin.sum_univ_three]
    change permEdge P i j +
        permEdge (Equiv.swap (P r) ((P ^ 2) r) * P *
          Equiv.swap (P r) ((P ^ 2) r)) i j +
        permEdge (reverseSecondOrbit (P ^ 2) r (P r) * Equiv.swap r ((P ^ 3) r)) i j =
      2 * permEdge P i j + permEdge (P ^ 2) i j
    omega

omit [DecidableEq V] in
/-- A nontrivial cycle on the full type is a permutation cycle. -/
theorem isCycle_of_isCycleOn_univ {P : Equiv.Perm V}
    (hn : 2 ≤ Fintype.card V) (hP : P.IsCycleOn Set.univ) : P.IsCycle := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  rw [Equiv.Perm.isCycle_iff_exists_isCycleOn]
  exact ⟨Set.univ, Set.nontrivial_univ, hP, by simp⟩

omit [Fintype V] [DecidableEq V] in
private theorem isCycleOn_univ_of_isCycle {P : Equiv.Perm V}
    (hP : P.IsCycle) (hfix : ∀ i, P i ≠ i) : P.IsCycleOn Set.univ := by
  convert hP.isCycleOn
  ext i
  simp [hfix i]

/-- Odd cycle squares are Hamilton cycles. -/
theorem cycleSquare_isCycleOn_of_odd {P : Equiv.Perm V}
    (hn : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hP : P.IsCycleOn Set.univ) : (P ^ 2).IsCycleOn Set.univ := by
  have hcycle := isCycle_of_isCycleOn_univ (by omega : 2 ≤ Fintype.card V) hP
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsupp : P.support = Finset.univ := by
    ext i
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact hP.apply_ne Set.nontrivial_univ (Set.mem_univ i)
  have hcop : Nat.Coprime 2 (orderOf P) := by
    rw [hcycle.orderOf]
    rw [hsupp, Finset.card_univ]
    exact hodd.coprime_two_left
  have hsquare : (P ^ 2).IsCycle := hcycle.pow_iff.mpr hcop
  have hsuppsq : (P ^ 2).support = P.support := by
    rw [hcycle.support_pow_eq_iff]
    have horder : orderOf P = Fintype.card V := by
      rw [hcycle.orderOf]
      rw [hsupp, Finset.card_univ]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (horder.symm ▸ hn)
  refine isCycleOn_univ_of_isCycle hsquare ?_
  intro i
  have hpfix : P i ≠ i :=
    hP.apply_ne Set.nontrivial_univ
      (Set.mem_univ i)
  have hiP : i ∈ P.support := Equiv.Perm.mem_support.mpr hpfix
  have hisq : i ∈ (P ^ 2).support := by
    rw [hsuppsq]
    exact hiP
  exact Equiv.Perm.mem_support.mp hisq

/-- Odd Hamilton cycles give the required three-layer packing. -/
theorem cycleSquare_packing_of_odd {P : Equiv.Perm V}
    (hn : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (hP : P.IsCycleOn Set.univ) :
    ∃ C : Fin 3 → Equiv.Perm V,
      (∀ s, (C s).IsCycleOn Set.univ) ∧
      ∀ i j, (∑ s, permEdge (C s) i j) =
        2 * permEdge P i j + permEdge (P ^ 2) i j := by
  let C : Fin 3 → Equiv.Perm V := ![P, P, P ^ 2]
  refine ⟨C, ?_, ?_⟩
  · intro s
    fin_cases s <;> simp [C, hP, cycleSquare_isCycleOn_of_odd hn hodd hP]
  · intro i j
    rw [Fin.sum_univ_three]
    simp [C]
    omega

/-- Two copies of a Hamilton cycle and one copy of its square split into three Hamilton cycles. -/
theorem cycleSquare_packing {P : Equiv.Perm V}
    (hn : 3 ≤ Fintype.card V) (hP : P.IsCycleOn Set.univ) :
    ∃ C : Fin 3 → Equiv.Perm V,
      (∀ s, (C s).IsCycleOn Set.univ) ∧
      ∀ i j, (∑ s, permEdge (C s) i j) =
        2 * permEdge P i j + permEdge (P ^ 2) i j := by
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · exact cycleSquare_packing_of_even hn heven hP
  · exact cycleSquare_packing_of_odd hn hodd hP

#print axioms cycleSquare_packing

end FractionalCuts
