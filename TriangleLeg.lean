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
theorem neutral_leg (he : ∀ i j, Even (D i j + q i + q j))
    (h : triError 3 q D a b c < 1) (ha : 3 ∣ q a) :
    (D a b + D a c) % 3 = D b c % 3 := by
  obtain ⟨h1,h2,h3⟩ := exact_triangle (by decide) he h
  omega

omit [Fintype V] [DecidableEq V] in
theorem neutral_two (he : ∀ i j, Even (D i j + q i + q j))
    (ha : 3 ∣ q a) (hb : 3 ∣ q b) (hab : D a b = 2) :
    2 ≤ triError 3 q D a b c := by
  have h := arm_total (by decide : 0 < 3) q D a b (he a b)
  have het := he a b
  rw [Nat.even_iff] at het
  have h4 : 4 ≤ armError 3 q D a b := by omega
  unfold triError
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show 2 * 2 ≤ armError 3 q D a b + armError 3 q D a c +
    armError 3 q D b c by omega)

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

#print axioms neutral_leg
end
end HalfCuts
