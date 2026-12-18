import TriangleBudget

/-!
# Lengths from a label to the median of a triple

If the three prices have no error, a congruence holds for each leg.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {D : V → V → ℕ} {q : V → ℕ} {a b c : V}

omit [Fintype V] [DecidableEq V] in
theorem exact_triangle {k : ℕ} (hk : 0 < k) (he : ∀ i j, Even (D i j + q i + q j))
    (h : triError k q D a b c < 1) :
    k ∣ D a b + q a + q b ∧ k ∣ D a c + q a + q c ∧ k ∣ D b c + q b + q c := by
  have hb : armError k q D a b + armError k q D a c + armError k q D b c < 2 := by
    unfold triError at h
    exact_mod_cast (show (armError k q D a b : ℝ) + armError k q D a c +
        armError k q D b c < 2 by linarith)
  have hdiv (i j : V) (hij : armError k q D i j < 2) : k ∣ D i j + q i + q j := by
    have ht := arm_total hk q D i j (he i j)
    rw [mul_assoc] at ht
    obtain ⟨m,hm⟩ := he i j
    refine ⟨2 * armPrice k q D i j, ?_⟩
    rw [mul_left_comm]
    omega
  exact ⟨hdiv _ _ (by omega),hdiv _ _ (by omega),hdiv _ _ (by omega)⟩

omit [Fintype V] [DecidableEq V] in
/-- Zero triangle error makes each full arm length a multiple of `2 * k`. -/
theorem exact_triangle_two_mul {k : ℕ} (hk : 0 < k)
    (he : ∀ i j, Even (D i j + q i + q j))
    (h : triError k q D a b c < 1) :
    2 * k ∣ D a b + q a + q b ∧ 2 * k ∣ D a c + q a + q c ∧
      2 * k ∣ D b c + q b + q c := by
  have hb : armError k q D a b + armError k q D a c + armError k q D b c < 2 := by
    unfold triError at h
    exact_mod_cast (show (armError k q D a b : ℝ) + armError k q D a c +
        armError k q D b c < 2 by linarith)
  have hdiv (i j : V) (hij : armError k q D i j < 2) :
      2 * k ∣ D i j + q i + q j := by
    have ht := arm_total hk q D i j (he i j)
    rw [mul_assoc] at ht
    obtain ⟨m, hm⟩ := he i j
    have hz : armError k q D i j = 0 := by omega
    refine ⟨armPrice k q D i j, ?_⟩
    rw [hz, zero_add] at ht
    simpa [mul_assoc] using ht
  exact ⟨hdiv _ _ (by omega),hdiv _ _ (by omega),hdiv _ _ (by omega)⟩

omit [Fintype V] [DecidableEq V] in
/-- A triangle leg with zero error makes its endpoint potential divisible by `k`. -/
theorem zero_dist_neutral_of {k : ℕ} (hk : 0 < k)
    (he : ∀ i j, Even (D i j + q i + q j))
    (ht : triError k q D a b c < 1) (hd : D a b + D a c = D b c) :
    k ∣ q a := by
  obtain ⟨h1,h2,h3⟩ := exact_triangle_two_mul hk he ht
  have hsum : 2 * k ∣ (D a b + q a + q b) + (D a c + q a + q c) :=
    Nat.dvd_add h1 h2
  have heq : (D a b + q a + q b) + (D a c + q a + q c) =
      (D b c + q b + q c) + 2 * q a := by omega
  rw [heq] at hsum
  have hsum' : 2 * k ∣ 2 * q a + (D b c + q b + q c) := by
    simpa [Nat.add_comm] using hsum
  have hq : 2 * k ∣ 2 * q a := (Nat.dvd_add_left h3).mp hsum'
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hq

omit [Fintype V] [DecidableEq V] in
/-- A nonzero residue gives two or more units of arm error. -/
theorem edge_error_of {k : ℕ} (hk : 0 < k) {a b : V}
    (he : ∀ i j, Even (D i j + q i + q j))
    (h : ¬ k ∣ D a b + q a + q b) : 2 ≤ armError k q D a b := by
  by_contra hn
  have ht := arm_total hk q D a b (he a b)
  rw [mul_assoc] at ht
  obtain ⟨m, hm⟩ := he a b
  have hz : armError k q D a b = 0 := by omega
  apply h
  refine ⟨2 * armPrice k q D a b, ?_⟩
  rw [hz, zero_add] at ht
  calc
    D a b + q a + q b = 2 * (k * armPrice k q D a b) := ht
    _ = k * (2 * armPrice k q D a b) := by ring

omit [Fintype V] [DecidableEq V] in
theorem neutral_leg {k : ℕ} (hk : 0 < k)
    (he : ∀ i j, Even (D i j + q i + q j))
    (h : triError k q D a b c < 1) (ha : k ∣ q a) :
    (D a b + D a c) % (2 * k) = D b c % (2 * k) := by
  obtain ⟨h1,h2,h3⟩ := exact_triangle_two_mul hk he h
  have hsum : (D a b + q a + q b) + (D a c + q a + q c) ≡
      D b c + q b + q c [MOD 2 * k] :=
    (h1.modEq_zero_nat.add h2.modEq_zero_nat).trans h3.modEq_zero_nat.symm
  have hqa : 2 * k ∣ 2 * q a := Nat.mul_dvd_mul_left 2 ha
  have hnorm : (D a b + D a c) + (q a + q a + (q b + q c)) ≡
      D b c + (q b + q c) [MOD 2 * k] := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsum
  have hremove : (D a b + D a c) + (q b + q c) ≡
      D b c + (q b + q c) [MOD 2 * k] := by
    have hz : q a + q a ≡ 0 [MOD 2 * k] := by
      simpa [two_mul] using hqa.modEq_zero_nat
    have hs : (D a b + D a c) + (q a + q a + (q b + q c)) ≡
        (D a b + D a c) + (0 + (q b + q c)) [MOD 2 * k] :=
      Nat.ModEq.rfl.add (hz.add Nat.ModEq.rfl)
    simpa using hs.symm.trans hnorm
  exact Nat.ModEq.add_right_cancel' (q b + q c) hremove

omit [Fintype V] [DecidableEq V] in
theorem error_symm {k : ℕ} (hs : ∀ i j, D i j = D j i) (i j : V) :
    armError k q D i j = armError k q D j i := by
  unfold armError armPrice
  rw [show D i j + q i + q j = D j i + q j + q i by rw [hs]; omega]

omit [Fintype V] in
theorem sends_witness {A : Finset V} {k : ℕ} (q : V → ℕ)
    (hs : ∀ i j, D i j = D j i) (h : hits A a b c = 1) :
    ∃ i j l, i ∈ A ∧ j ∉ A ∧ l ∉ A ∧ (∀ S, hits S i j l = hits S a b c) ∧
      triError k q D i j l = triError k q D a b c := by
  by_cases ha : a ∈ A
  · have hb : b ∉ A := by intro hb; simp only [hits,if_pos ha,if_pos hb] at h; omega
    have hc : c ∉ A := by intro hc; simp [hits,ha,hb,hc] at h
    exact ⟨a,b,c,ha,hb,hc,fun _ => rfl,rfl⟩
  by_cases hb : b ∈ A
  · have hc : c ∉ A := by intro hc; simp [hits,ha,hb,hc] at h
    refine ⟨b,a,c,hb,ha,hc,fun S => by unfold hits; omega,?_⟩
    unfold triError
    rw [error_symm hs b a]
    ring
  have hc : c ∈ A := by simpa [hits,ha,hb] using h
  refine ⟨c,a,b,hc,ha,hb,fun S => by unfold hits; omega,?_⟩
  unfold triError
  rw [error_symm hs c a,error_symm hs c b]
  ring

omit [Fintype V] in
theorem hits_disjoint {A B : Finset V} (hd : Disjoint A B) (a b c : V) :
    hits A a b c + hits B a b c ≤ 3 := by
  have hp (i : V) : (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) ≤ 1 := by
    split_ifs with ha hb <;> first | decide | exact (disjoint_left.mp hd ha hb).elim
  unfold hits
  have ha := hp a
  have hb := hp b
  have hc := hp c
  omega

theorem hits_compl (A : Finset V) (a b c : V) :
    hits Aᶜ a b c + hits A a b c = 3 := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
    simp [hits,ha,hb,hc]

#print axioms exact_triangle_two_mul
#print axioms zero_dist_neutral_of
#print axioms edge_error_of
#print axioms neutral_leg
end
end HalfCuts
