import TriangleLeg

/-!
# Opposite terminal regions

If the price error is zero, the third cut is necessary for a single label.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] in
private theorem sends_value (S : Finset V) (a b c : V) :
    sends S a b c = 0 ∨ sends S a b c = 1 := by
  unfold sends
  split <;> simp

omit [Fintype V] in
private theorem opposite_distance
    (D : V → V → ℕ) (A B C : Finset V)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across A a b + across B a b)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : D a b = 4 := by
  have haB : a ∉ B := fun h => Finset.disjoint_left.mp hab ha h
  have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hab h hb
  have haC : a ∉ C := fun h => Finset.disjoint_left.mp hac ha h
  have hbC : b ∉ C := fun h => Finset.disjoint_left.mp hbc hb h
  simp [hd, across, ha, hb, haB, hbA, haC, hbC]

omit [Fintype V] in
private theorem opposite_symm
    (D : V → V → ℕ) (A B C : Finset V)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across A a b + across B a b) :
    ∀ i j, D i j = D j i := by
  intro i j
  have hs (S : Finset V) : across S i j = across S j i := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [across, hi, hj]
  rw [hd i j, hd j i, hs A, hs B, hs C]

omit [Fintype V] in
private theorem no_opposite_in_exact
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ a b, Even (D a b + q a + q b))
    (A B C : Finset V)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hna : ∀ a ∈ A, 3 ∣ q a) (hnb : ∀ b ∈ B, 3 ∣ q b)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across A a b + across B a b)
    {i j l : V} (hiA : i ∈ A) (hjB : j ∈ B)
    (herr : triError 3 q D i j l < 1) : False := by
  have hD := opposite_distance D A B C hab hac hbc hd hiA hjB
  obtain ⟨qi, hqi⟩ := hna i hiA
  obtain ⟨qj, hqj⟩ := hnb j hjB
  obtain ⟨m, hm⟩ := (exact_triangle (by decide : 0 < 3) he herr).1
  omega

omit [Fintype V] in
private theorem neutral_others_in_third
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ a b, Even (D a b + q a + q b))
    (A B C : Finset V)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across A a b + across B a b)
    {i j l : V} (hiA : i ∈ A) (hjA : j ∉ A) (hlA : l ∉ A)
    (hiB : i ∉ B) (hjB : j ∉ B) (hlB : l ∉ B) (hiC : i ∉ C)
    (herr : triError 3 q D i j l < 1) (hqi : 3 ∣ q i) :
    j ∈ C ∧ l ∈ C := by
  have hleg := neutral_leg (by decide : 0 < 3) he herr hqi
  have hjC : j ∈ C := by
    by_cases hjC : j ∈ C
    · exact hjC
    by_cases hlC : l ∈ C
    · exfalso
      norm_num [hd, across, hiA, hjA, hlA, hiB, hjB, hlB, hiC, hjC, hlC] at hleg
    · exfalso
      norm_num [hd, across, hiA, hjA, hlA, hiB, hjB, hlB, hiC, hjC, hlC] at hleg
  have hlC : l ∈ C := by
    by_cases hlC : l ∈ C
    · exact hlC
    exfalso
    norm_num [hd, across, hiA, hjA, hlA, hiB, hjB, hlB, hiC, hjC, hlC] at hleg
  exact ⟨hjC, hlC⟩

private theorem exact_singleton_through
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ a b, Even (D a b + q a + q b))
    (A B C : Finset V)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hna : ∀ a ∈ A, 3 ∣ q a) (hnb : ∀ b ∈ B, 3 ∣ q b)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across A a b + across B a b)
    (a b c : V) (herr : triError 3 q D a b c < 1)
    (hone : sends A a b c = 1) :
    sends B a b c = 0 ∧ sends Cᶜ a b c = 1 := by
  have hsym := opposite_symm D A B C hd
  obtain ⟨i, j, l, hiA, hjA, hlA, hhits, herrEq⟩ :=
    sends_witness q hsym (by simpa [sends] using hone)
  have hiB : i ∉ B := fun hiB => Finset.disjoint_left.mp hab hiA hiB
  have hiC : i ∉ C := fun hiC => Finset.disjoint_left.mp hac hiA hiC
  have herrI : triError 3 q D i j l < 1 := by
    rw [herrEq]
    exact herr
  have hjB : j ∉ B := by
    intro hjB
    exact no_opposite_in_exact (q := q) (D := D) (he := he)
      (A := A) (B := B) (C := C) hab hac hbc hna hnb hd
      hiA hjB herrI
  have hlB : l ∉ B := by
    intro hlB
    have herrSwap : triError 3 q D i l j = triError 3 q D i j l := by
      unfold triError
      rw [error_symm hsym l j]
      ring
    exact no_opposite_in_exact (q := q) (D := D) (he := he)
      (A := A) (B := B) (C := C) hab hac hbc hna hnb hd
      hiA hlB (herrSwap.trans_lt herrI)
  obtain ⟨hjC, hlC⟩ := neutral_others_in_third (q := q) (D := D) he A B C hd
    hiA hjA hlA hiB hjB hlB hiC herrI (hna i hiA)
  constructor
  · have hzero : hits B i j l = 0 := by simp [hits, hiB, hjB, hlB]
    unfold sends
    rw [← hhits B, hzero]
    simp
  · have hone' : hits Cᶜ i j l = 1 := by simp [hits, hiC, hjC, hlC]
    unfold sends
    rw [← hhits Cᶜ, hone']
    simp

private theorem opposite_pointwise
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ a b, Even (D a b + q a + q b))
    (A B C : Finset V)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hna : ∀ a ∈ A, 3 ∣ q a) (hnb : ∀ b ∈ B, 3 ∣ q b)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across A a b + across B a b) (a b c : V) :
    sends A a b c + sends B a b c ≤
      sends Cᶜ a b c + 2 * triError 3 q D a b c := by
  by_cases herr : 1 ≤ triError 3 q D a b c
  · rcases sends_value A a b c with hA | hA <;>
      rcases sends_value B a b c with hB | hB <;>
      simp [hA, hB]
    all_goals have hC : 0 ≤ sends Cᶜ a b c := by unfold sends; positivity
    all_goals linarith
  have herr' : triError 3 q D a b c < 1 := lt_of_not_ge herr
  rcases sends_value A a b c with hA | hA
  · rcases sends_value B a b c with hB | hB
    · simp [hA, hB]
      have hC : 0 ≤ sends Cᶜ a b c := by unfold sends; positivity
      linarith [triError_nonneg 3 q D a b c]
    · obtain ⟨hAzero, hCone⟩ := exact_singleton_through q D he B A C
        hab.symm hbc hac hnb hna (by
          intro i j
          rw [hd]
          omega) a b c herr' hB
      rw [hA, hB, hCone]
      linarith [triError_nonneg 3 q D a b c]
  obtain ⟨hBzero, hCone⟩ := exact_singleton_through q D he A B C
    hab hac hbc hna hnb hd a b c herr' hA
  rw [hA, hBzero, hCone]
  linarith [triError_nonneg 3 q D a b c]

/-- Opposite neutral regions give a lower bound of one. -/
theorem opposite_tips (hu : TripleWeights U)
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ a b, Even (D a b + q a + q b))
    (A B C : Finset V)
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hna : ∀ a ∈ A, 3 ∣ q a) (hnb : ∀ b ∈ B, 3 ∣ q b)
    (hd : ∀ a b, D a b = across A a b + across B a b + across C a b +
      across A a b + across B a b) :
    1 ≤ weigh U (triError 3 q D) + spare U A + spare U B + spare U C := by
  have hp := weigh_le hu (opposite_pointwise q D he A B C hab hac hbc hna hnb hd)
  change weigh U (sends A + sends B) ≤
    weigh U (sends Cᶜ + (2 : ℝ) • triError 3 q D) at hp
  rw [map_add, map_add, map_smul, smul_eq_mul] at hp
  have hCcomp : large Cᶜ := ⟨hc.2, by simpa using hc.1⟩
  have hupper := sends_upper hu hCcomp
  have hspare : spare U Cᶜ = spare U C := by
    unfold spare
    rw [compl_compl]
    ring
  rw [hspare] at hupper
  have hlowA := sends_lower hu ha
  have hlowB := sends_lower hu hb
  have hnonA := spare_nonneg hu ha
  have hnonB := spare_nonneg hu hb
  linarith

#print axioms opposite_tips
end
end HalfCuts
