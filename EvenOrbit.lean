import OddMatching

/-!
# Even-orbit involutions

Each invariant subset of a permutation has an even size.
Thus each orbit of the permutation has an even length.
The involution pairs adjacent vertices on each orbit.
-/

namespace OddMatching

private theorem minimalPeriod_pos {V : Type} [Fintype V] (σ : Equiv.Perm V) (r : V) :
    0 < Function.minimalPeriod σ r := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ) ?_
  change σ^[orderOf σ] r = r
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

private theorem even_minimalPeriod {V : Type} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (he : ∀ S : Finset V, (∀ a, a ∈ S ↔ σ a ∈ S) → Even S.card) (r : V) :
    Even (Function.minimalPeriod σ r) := by
  set p := Function.minimalPeriod σ r
  have hp : 0 < p := minimalPeriod_pos σ r
  let S : Finset V := (Finset.range p).image (fun k => σ^[k] r)
  have hcard : S.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro m hm n hn hmn
    rw [Finset.mem_coe, Finset.mem_range] at hm hn
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hm hn).mp hmn
  have hinv : ∀ a, a ∈ S ↔ σ a ∈ S := by
    intro a
    constructor
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      refine Finset.mem_image.mpr ⟨(k + 1) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨k, hk, hka⟩
      rw [Finset.mem_range] at hk
      rcases k with _ | m
      · refine Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        apply σ.injective
        rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp,
          Function.iterate_minimalPeriod]
        exact hka
      · refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
        apply σ.injective
        rw [← Function.iterate_succ_apply' σ]
        exact hka
  simpa [hcard] using he S hinv

private theorem apply_ne_self {V : Type} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (he : ∀ S : Finset V, (∀ a, a ∈ S ↔ σ a ∈ S) → Even S.card) (a : V) :
    σ a ≠ a := by
  intro h
  have hinv : ∀ x, x ∈ ({a} : Finset V) ↔ σ x ∈ ({a} : Finset V) := by
    intro x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx => by rw [hx, h], fun hx => σ.injective (hx.trans h.symm)⟩
  have h1 : Even ({a} : Finset V).card := he {a} hinv
  rw [Finset.card_singleton] at h1
  exact Nat.not_even_one h1

/-- If each invariant subset of a permutation has an even size, an involution moves each vertex one step on its orbit. -/
theorem even_orbit_mate {V : Type} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (he : ∀ S : Finset V, (∀ a, a ∈ S ↔ σ a ∈ S) → Even S.card) :
    ∃ f : V → V, Function.Involutive f ∧ (∀ a, f a ≠ a) ∧ ∀ a, f a = σ a ∨ σ (f a) = a := by
  letI : Setoid V := Equiv.Perm.SameCycle.setoid σ
  let rep : V → V := fun a => Quotient.out (Quotient.mk' a)
  have hrep_sc : ∀ a, σ.SameCycle (rep a) a := fun a =>
    Quotient.exact (Quotient.out_eq (Quotient.mk' a))
  have hrep_eq : ∀ {a b}, σ.SameCycle a b → rep a = rep b := fun h =>
    congrArg Quotient.out (Quotient.sound h)
  have hex : ∀ a, ∃ k < Function.minimalPeriod σ (rep a), σ^[k] (rep a) = a := by
    intro a
    obtain ⟨n, hn⟩ := (hrep_sc a).exists_nat_pow_eq
    refine ⟨n % Function.minimalPeriod σ (rep a),
      Nat.mod_lt _ (minimalPeriod_pos σ (rep a)), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
    exact hn
  let idx : V → ℕ := fun a => Classical.choose (hex a)
  have hidx_lt : ∀ a, idx a < Function.minimalPeriod σ (rep a) := fun a =>
    (Classical.choose_spec (hex a)).1
  have hidx_eq : ∀ a, σ^[idx a] (rep a) = a := fun a =>
    (Classical.choose_spec (hex a)).2
  have hidx_unique : ∀ a k,
      k < Function.minimalPeriod σ (rep a) → σ^[k] (rep a) = a → idx a = k := by
    intro a k hk hka
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hidx_lt a) hk).mp
      ((hidx_eq a).trans hka.symm)
  let f : V → V := fun a => if idx a % 2 = 0 then σ a else σ⁻¹ a
  have hstep : ∀ a, f a = σ a ∨ σ (f a) = a := by
    intro a
    dsimp only [f]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (σ.apply_inv_self a)
  refine ⟨f, ?_, ?_, hstep⟩
  · intro a
    have hpeven : Function.minimalPeriod σ (rep a) % 2 = 0 :=
      Nat.even_iff.mp (even_minimalPeriod σ he (rep a))
    have hlt : idx a < Function.minimalPeriod σ (rep a) := hidx_lt a
    by_cases hpar : idx a % 2 = 0
    · have hfa : f a = σ a := if_pos hpar
      have hr : rep (σ a) = rep a :=
        hrep_eq (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ a))
      have hidx_next : idx (σ a) = idx a + 1 := by
        apply hidx_unique (σ a) (idx a + 1)
        · rw [hr]; omega
        · rw [hr, Function.iterate_succ_apply', hidx_eq a]
      have hpar' : idx (σ a) % 2 ≠ 0 := by omega
      rw [hfa]
      dsimp only [f]
      rw [if_neg hpar', σ.inv_apply_self]
    · have hfa : f a = σ⁻¹ a := if_neg hpar
      have hr : rep (σ⁻¹ a) = rep a :=
        hrep_eq (Equiv.Perm.sameCycle_inv_apply_right.mpr (Equiv.Perm.SameCycle.refl σ a)).symm
      have hidx_prev : idx (σ⁻¹ a) = idx a - 1 := by
        apply hidx_unique (σ⁻¹ a) (idx a - 1)
        · rw [hr]; omega
        · rw [hr]
          apply σ.injective
          rw [σ.apply_inv_self, ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega : 1 ≤ idx a), hidx_eq a]
      have hpar' : idx (σ⁻¹ a) % 2 = 0 := by omega
      rw [hfa]
      dsimp only [f]
      rw [if_pos hpar', σ.apply_inv_self]
  · intro a hfa
    rcases hstep a with h | h
    · exact apply_ne_self σ he a (h.symm.trans hfa)
    · rw [hfa] at h
      exact apply_ne_self σ he a h

#print axioms even_orbit_mate

end OddMatching
