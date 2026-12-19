import PentTree

/-!
# Mixed structure of the pentagon tree

The replacement of one pentagon by three triangles gives a `Mixed` structure when it is feasible.
-/

namespace SquareAxes

open Finset FractionalCuts Pent

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

open TourCertificate

private def branchIdx (q : Fin 3 × Fin 3) : Fin 5 ⊕ Fin 4 :=
  ![![.inl 0, .inl 1, .inr 0],
    ![.inr 1, .inl 2, .inr 2],
    ![.inr 3, .inl 3, .inl 4]] q.1 q.2

omit [Fintype V] [DecidableEq V] in
private lemma branch_eq (p : Fin 5 → V) (i j : Fin 3) :
    branch p i j = Sum.map p id (branchIdx (i, j)) := by
  fin_cases i <;> fin_cases j <;> rfl

omit [Fintype V] [DecidableEq V] in
lemma branch_eq_inl {i j : Fin 3} {u : V} (hb : branch p i j = .inl u) :
    ∃ k, u = p k := by
  rw [branch_eq] at hb
  cases hq : branchIdx (i, j) with
  | inl k =>
    rw [hq] at hb
    exact ⟨k, (Sum.inl.inj hb).symm⟩
  | inr k =>
    rw [hq] at hb
    cases hb

omit [Fintype V] [DecidableEq V] in
private lemma branch_inj (hp : Function.Injective p) {i₁ j₁ i₂ j₂ : Fin 3}
    (hb : branch p i₁ j₁ = branch p i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hidx : Function.Injective branchIdx := by
    intro a b hab
    revert a b hab
    decide
  rw [branch_eq, branch_eq] at hb
  exact Prod.mk.inj (hidx (hp.sumMap Function.injective_id hb))

omit [Fintype V] in
private lemma edgeUse_eq_zero {a b u w : V} (ha : u ≠ a) (hb : u ≠ b) :
    edgeUse a b u w = 0 := by
  simp [edgeUse, ha, hb]

omit [Fintype V] in
private lemma edgeUse_ne_zero {a b u w : V} (h : edgeUse a b u w ≠ 0) :
    (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
  unfold edgeUse at h
  split_ifs at h with h1 h2 h2
  · exact .inl h1
  · exact .inl h1
  · exact .inr h2
  · exact absurd rfl h

omit [Fintype V] in
private lemma removed_eq_zero_of_ne {u w : V} (hu : ∀ k, u ≠ p k) :
    removed p u w = 0 := by
  rw [removed, edgeUse_eq_zero (hu 1) (hu 2), edgeUse_eq_zero (hu 2) (hu 3),
    edgeUse_eq_zero (hu 4) (hu 0)]

private lemma branch_tri (h : OnePentagon v t p x) {k a b : Fin 3} (hab : a ≠ b) :
    expand p x (branch p k a) (branch p k b) = 1 / 2 := by
  have h01 : x (p 0) (p 1) = 1 / 2 := h.pent 0
  have h10 : x (p 1) (p 0) = 1 / 2 := by rw [h.feasible.symm]; exact h01
  have h34 : x (p 3) (p 4) = 1 / 2 := h.pent 3
  have h43 : x (p 4) (p 3) = 1 / 2 := by rw [h.feasible.symm]; exact h34
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [branch, expand, removed, spoke, Pent.inner, edgeUse,
      h.inj.eq_iff, h01, h10, h34, h43] at hab ⊢

private lemma removed_eq_zero_of_pos (h : OnePentagon v t p x) {u w : V}
    (h0 : 0 < expand p x (.inl u) (.inl w)) : removed p u w = 0 := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ (removed p u w : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  have hx : x u w = 1 / 2 := by
    have hdisj : edgeUse (p 1) (p 2) u w ≠ 0 ∨ edgeUse (p 2) (p 3) u w ≠ 0 ∨
        edgeUse (p 4) (p 0) u w ≠ 0 := by
      unfold removed at hne
      omega
    rcases hdisj with he | he | he
    · rcases edgeUse_ne_zero he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.pent 1
      · rw [h.feasible.symm]; exact h.pent 1
    · rcases edgeUse_ne_zero he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.pent 2
      · rw [h.feasible.symm]; exact h.pent 2
    · rcases edgeUse_ne_zero he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.pent 4
      · rw [h.feasible.symm]; exact h.pent 4
  simp only [expand] at h0
  linarith

omit [Fintype V] in
private lemma spoke_pos {u : V} {j : Fin 4} (hs : 0 < spoke p u j) :
    ∃ k a b, a ≠ b ∧ Sum.inl u = branch p k a ∧ Sum.inr j = branch p k b := by
  fin_cases j
  · dsimp [spoke] at hs
    split_ifs at hs with h0 h1 h1
    · exact ⟨0, 0, 2, by decide, by rw [h0]; rfl, rfl⟩
    · exact ⟨0, 0, 2, by decide, by rw [h0]; rfl, rfl⟩
    · exact ⟨0, 1, 2, by decide, by rw [h1]; rfl, rfl⟩
    · omega
  · dsimp [spoke] at hs
    split_ifs at hs with h2
    · exact ⟨1, 1, 0, by decide, by rw [h2]; rfl, rfl⟩
    · omega
  · dsimp [spoke] at hs
    split_ifs at hs with h2
    · exact ⟨1, 1, 2, by decide, by rw [h2]; rfl, rfl⟩
    · omega
  · dsimp [spoke] at hs
    split_ifs at hs with h3 h4 h4
    · exact ⟨2, 1, 0, by decide, by rw [h3]; rfl, rfl⟩
    · exact ⟨2, 1, 0, by decide, by rw [h3]; rfl, rfl⟩
    · exact ⟨2, 2, 0, by decide, by rw [h4]; rfl, rfl⟩
    · omega

private lemma inner_eq_one {i j : Fin 4} (hi : Pent.inner i j = 1) :
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  revert i j hi
  decide

theorem OnePentagon.mixed (h : OnePentagon v t p x)
    (hy : SubtourFeasible (expand p x)) :
    Mixed (squares v) (triangles t p) (expand p x) where
  feasible := hy
  injective := Sum.inl_injective.comp h.injective
  half i a := by
    simp [squares, expand, removed_eq_zero_of_ne (h.square_ne (i, a)), h.half i a]
  unique := by
    rintro ⟨i₁ | i₁, j₁⟩ ⟨i₂ | i₂, j₂⟩ he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.unique (Sum.inl.inj he))
      rfl
    · obtain ⟨k, hk⟩ := branch_eq_inl he.symm
      exact absurd hk (h.tri_ne (i₁, j₁) k)
    · obtain ⟨k, hk⟩ := branch_eq_inl he
      exact absurd hk (h.tri_ne (i₂, j₂) k)
    · obtain ⟨rfl, rfl⟩ := branch_inj h.inj he
      rfl
  apart a := by
    rintro ⟨i | i, j⟩ he
    · exact h.apart a (i, j) (Sum.inl.inj he)
    · obtain ⟨k, hk⟩ := branch_eq_inl he.symm
      exact h.square_ne a k hk
  tri := by
    rintro (i | k) a b hab
    · simp [triangles, expand, removed_eq_zero_of_ne (h.tri_ne (i, a)), h.tri i a b hab]
    · exact branch_tri h hab
  support := by
    rintro (u | i) (w | j) h0 h1
    · have hrem := removed_eq_zero_of_pos h h0
      simp only [expand, hrem, Nat.cast_zero, zero_div, sub_zero] at h0 h1
      rcases h.support u w h0 h1 with
        ⟨i, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, a, b, hab, rfl, rfl⟩ |
        ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact .inl ⟨i, a, .inl ⟨rfl, rfl⟩⟩
      · exact .inl ⟨i, a, .inr ⟨rfl, rfl⟩⟩
      · exact .inr ⟨.inl i, a, b, hab, rfl, rfl⟩
      · fin_cases i
        · exact .inr ⟨.inr 0, 0, 1, by decide, rfl, rfl⟩
        · simp [removed, edgeUse] at hrem
        · simp [removed, edgeUse] at hrem
        · exact .inr ⟨.inr 2, 1, 2, by decide, rfl, rfl⟩
        · simp [removed, edgeUse] at hrem
      · fin_cases i
        · exact .inr ⟨.inr 0, 1, 0, by decide, rfl, rfl⟩
        · simp [removed, edgeUse] at hrem
        · simp [removed, edgeUse] at hrem
        · exact .inr ⟨.inr 2, 2, 1, by decide, rfl, rfl⟩
        · simp [removed, edgeUse] at hrem
    · have hs : 0 < spoke p u j := by
        simp only [expand] at h0
        exact_mod_cast (show (0 : ℝ) < (spoke p u j : ℝ) by linarith)
      obtain ⟨k, a, b, hab, hu, hw⟩ := spoke_pos hs
      exact .inr ⟨.inr k, a, b, hab, hu, hw⟩
    · have hs : 0 < spoke p w i := by
        simp only [expand] at h0
        exact_mod_cast (show (0 : ℝ) < (spoke p w i : ℝ) by linarith)
      obtain ⟨k, a, b, hab, hw, hu⟩ := spoke_pos hs
      exact .inr ⟨.inr k, b, a, hab.symm, hu, hw⟩
    · have hi : Pent.inner i j = 1 := by
        simp only [expand] at h0 h1
        have hpos : 0 < Pent.inner i j := by
          exact_mod_cast (show (0 : ℝ) < (Pent.inner i j : ℝ) by linarith)
        have hlt : Pent.inner i j < 2 := by
          exact_mod_cast (show (Pent.inner i j : ℝ) < (2 : ℕ) by push_cast; linarith)
        omega
      rcases inner_eq_one hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨.inr 1, 0, 2, by decide, rfl, rfl⟩
      · exact .inr ⟨.inr 1, 2, 0, by decide, rfl, rfl⟩

#print axioms OnePentagon.mixed

end SquareAxes
