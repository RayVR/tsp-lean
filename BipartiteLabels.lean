import BipartiteArcs

/-!
# Three colors on the bipartite cycles

Two cities on the same cycle of `rotate` have the same first two coordinates.
The three core ports on each cycle have different colors.
Each core rail edge has the same opposite color at its two ends.
-/

namespace PortArcs.Bipartite

open Finset

private lemma rotate_symm_apply {A : Type} {n : ℕ} (b : Bool) (a : A) (i : Fin (n + 3)) :
    rotate.symm (b, a, i) = (b, a, i - 1) := by
  simp [rotate, sub_eq_add_neg]

private lemma rotate_zpow_fst_snd {A : Type} {n : ℕ} (k : ℤ) (v : City A n) :
    ((rotate ^ k) v).1 = v.1 ∧ ((rotate ^ k) v).2.1 = v.2.1 := by
  induction k using Int.induction_on generalizing v with
  | hz => simp
  | hp k ih =>
    simpa [zpow_add_one] using ih (rotate v)
  | hn k ih =>
    simpa [zpow_sub_one] using ih (rotate.symm v)

private lemma sameCycle_rotate {A : Type} {n : ℕ} {u v : City A n}
    (h : rotate.SameCycle u v) : u.1 = v.1 ∧ u.2.1 = v.2.1 := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨(rotate_zpow_fst_snd k u).1.symm, (rotate_zpow_fst_snd k u).2.symm⟩

private lemma val_one_fin {n : ℕ} : (1 : Fin (n + 3)).val = 1 :=
  show 1 % (n + 3) = 1 from Nat.mod_eq_of_lt (by omega)

private lemma val_two_fin {n : ℕ} : (2 : Fin (n + 3)).val = 2 :=
  show 2 % (n + 3) = 2 from Nat.mod_eq_of_lt (by omega)

private lemma core_cases {n : ℕ} {i : Fin (n + 3)} (hi : i.val < 3) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext (h.trans val_one_fin.symm)
  · right; right; exact Fin.ext (h.trans val_two_fin.symm)

/-- The function `color` gives labels on the bipartite cycles. -/
theorem labels {A : Type} [Fintype A] {n : ℕ} (P : Fin (n+3) → Equiv.Perm A) :
    Labels rotate (rail P) core color (fun a b e => a ≠ b ∧ a ≠ e ∧ b ≠ e) := by
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by simp [Fin.ext_iff, val_one_fin]
  have h02 : (0 : Fin (n + 3)) ≠ 2 := by simp [Fin.ext_iff, val_two_fin]
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by simp [Fin.ext_iff, val_one_fin, val_two_fin]
  have hm0 : (0 : Fin (n + 3)) - 1 ≠ 0 := by
    intro h; exact h01 (by simpa using sub_eq_iff_eq_add.mp h)
  have hm1 : (0 : Fin (n + 3)) - 1 ≠ 1 := by
    intro h
    have : (0 : Fin (n + 3)) = 1 + 1 := sub_eq_iff_eq_add.mp h
    exact h02 (by simpa [one_add_one_eq_two] using this)
  have h21 : (2 : Fin (n + 3)) - 1 = 1 := by
    rw [← one_add_one_eq_two, add_sub_cancel_right]
  have hs0 : switch (0 : Fin (n + 3)) = 1 := Equiv.swap_apply_left 0 1
  have hs1 : switch (1 : Fin (n + 3)) = 0 := Equiv.swap_apply_right 0 1
  have hs2 : switch (2 : Fin (n + 3)) = 2 := Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm
  constructor
  · rintro ⟨b, a, i⟩ hi
    have hi' : i.val < 3 := (mem_filter.mp hi).2
    have hsw : (if b then switch i else i).val < 3 := by
      rcases core_cases hi' with rfl | rfl | rfl <;> cases b <;>
        simp [hs0, hs1, hs2, val_one_fin, val_two_fin]
    refine ⟨⟨(if b then switch i else i).val, hsw⟩, ?_⟩
    rcases core_cases hi' with rfl | rfl | rfl <;> cases b <;>
      simp [rotate_symm_apply, rail, color, hs0, hs1, hs2, h01, h02, h12,
        h01.symm, h02.symm, h12.symm, hm0, hm1, h21, val_one_fin, val_two_fin, Fin.ext_iff]
  · rintro ⟨b, a, i⟩ hi
    have hi' : 3 ≤ i.val := Nat.le_of_not_lt fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hi0 : i ≠ 0 := fun h => by subst h; simp at hi'
    have hi1 : i ≠ 1 := fun h => by subst h; rw [val_one_fin] at hi'; omega
    have hp0 : i - 1 ≠ 0 := fun h => hi1 (by simpa using sub_eq_iff_eq_add.mp h)
    have hp1 : i - 1 ≠ 1 := fun h => by
      have h2 : i = 2 := by
        simpa [one_add_one_eq_two] using sub_eq_iff_eq_add.mp h
      subst h2; rw [val_two_fin] at hi'; omega
    refine ⟨by simp [rotate_symm_apply, color, hi0, hi1, hp0, hp1], 2, ?_⟩
    cases b <;> simp [rail, switch, Equiv.swap_apply_of_ne_of_ne hi0 hi1, color, hi0, hi1]
  · rintro ⟨b, a, i⟩ hi ⟨b', a', j⟩ hj hcyc hne
    obtain ⟨rfl, rfl⟩ := sameCycle_rotate hcyc
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hi' : i.val < 3 := (mem_filter.mp hi).2
    have hj' : j.val < 3 := (mem_filter.mp hj).2
    have hc : color (b, a, i) ≠ color (b, a, j) := by
      rcases core_cases hi' with rfl | rfl | rfl <;>
        rcases core_cases hj' with rfl | rfl | rfl <;>
        cases b <;>
        simp_all [color, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    exact (show ∀ x y : Fin 3, x ≠ y → ∃ e, x ≠ y ∧ x ≠ e ∧ y ≠ e by decide) _ _ hc

#print axioms labels

open FractionalCuts FundamentalMatch RailBridge.Subdivision

/-- The first three permutations can connect the cycles. The other permutations are arbitrary. -/
theorem tours {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (P : Fin (n + 3) → Equiv.Perm A)
    (hc : ∀ f g : A → Bool,
      (∀ a (i : Fin (n + 3)), i.val < 3 → f a = g (P i a)) → ∀ a b, f a = f b)
    (r : City A n) :
    SubtourFeasible (table (rail P) rotate rotate.symm (1/2)) ∧
      WalkBudget (table (rail P) rotate rotate.symm (1/2)) 1 ∧
      EqualTours r (table (rail P) rotate rotate.symm (1/2)) 1 := by
  refine three_colors rotate_ne (rail_matching P) (connected_core P hc) color (labels P) ?_ r
  have hn : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨r.2.1⟩
  simp only [City, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith

/-- There is one rail between each left cycle and each right cycle. -/
theorem complete (n : ℕ) (r : City (Fin (n + 3)) n) :
    let M := rail (fun i : Fin (n + 3) => Equiv.addRight i)
    SubtourFeasible (table M rotate rotate.symm (1/2)) ∧
      WalkBudget (table M rotate rotate.symm (1/2)) 1 ∧
      EqualTours r (table M rotate rotate.symm (1/2)) 1 :=
  tours (fun i => Equiv.addRight i) addRight_connected r

#print axioms tours
#print axioms complete

end PortArcs.Bipartite
