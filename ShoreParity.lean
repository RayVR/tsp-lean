import ParityMetric
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Parity of functions on a family of sets

Each set in `A` has an even number of points of `p`.
Two vertices that are in the same sets of `A` have the same value of `f`.
Then the sum `∑ i, ∑ j, f (p i j)` is zero.
-/

namespace RailBridge.Uniform
open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq I] in
private lemma sum_const_on (A : Finset (Finset V)) (p : I → Fin 4 → V)
    (he : ∀ S ∈ A, (∑ i, ∑ j, if p i j ∈ S then (1 : ZMod 2) else 0) = 0)
    (U : Option (Finset V)) (hU : ∀ T ∈ U, T ∈ A) (c : ZMod 2) (f : V → ZMod 2)
    (h1 : ∀ x, (∀ T ∈ U, x ∈ T) → f x = c)
    (h0 : ∀ x, ¬ (∀ T ∈ U, x ∈ T) → f x = 0) :
    ∑ i, ∑ j, f (p i j) = 0 := by
  cases U with
  | none =>
    have hfc : ∀ x, f x = c := fun x => h1 x (by simp)
    have h4 : ∑ _ : Fin 4, c = 0 := by
      simp only [sum_const, card_fin, nsmul_eq_mul]
      exact mul_eq_zero_of_left rfl c
    simp [hfc, h4]
  | some S =>
    have hSA : S ∈ A := hU S rfl
    have hmul : ∀ x, f x = c * (if x ∈ S then (1 : ZMod 2) else 0) := by
      intro x
      by_cases hx : x ∈ S
      · simp [hx, h1 x (by simpa using hx)]
      · simp [hx, h0 x (by simpa using hx)]
    simp_rw [hmul, ← mul_sum]
    rw [he S hSA, mul_zero]

omit [Fintype V] [DecidableEq I] in
private lemma shore_parity_aux (A : Finset (Finset V)) (p : I → Fin 4 → V)
    (hi : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty → S ∩ T ∈ A)
    (he : ∀ S ∈ A, (∑ i, ∑ j, if p i j ∈ S then (1 : ZMod 2) else 0) = 0)
    (B : Finset (Finset V)) (hBA : B ⊆ A) :
    ∀ (U : Option (Finset V)), (∀ T ∈ U, T ∈ A) →
      ∀ (f : V → ZMod 2),
        (∀ x, ¬ (∀ T ∈ U, x ∈ T) → f x = 0) →
        (∀ x y, (∀ T ∈ U, x ∈ T) → (∀ T ∈ U, y ∈ T) →
          (∀ S ∈ B, x ∈ S ↔ y ∈ S) → f x = f y) →
        ∑ i, ∑ j, f (p i j) = 0 := by
  classical
  induction B using Finset.induction with
  | empty =>
    intro U hU f hsupp hconst
    by_cases hne : ∃ x₀, ∀ T ∈ U, x₀ ∈ T
    · obtain ⟨x₀, hx₀⟩ := hne
      exact sum_const_on A p he U hU (f x₀) f
        (fun x hx => hconst x x₀ hx hx₀ (by simp)) hsupp
    · have hf0 : ∀ x, f x = 0 := fun x => hsupp x fun hx => hne ⟨x, hx⟩
      simp [hf0]
  | @insert S B _ ih =>
    intro U hU f hsupp hconst
    have hSA : S ∈ A := hBA (mem_insert_self S B)
    have hB : B ⊆ A := (subset_insert S B).trans hBA
    let P : V → Prop := fun x =>
      (∀ T ∈ U, x ∈ T) ∧ ∃ y, (∀ T ∈ U, y ∈ T) ∧ y ∉ S ∧ ∀ R ∈ B, x ∈ R ↔ y ∈ R
    let g : V → ZMod 2 := fun x => if h : P x then f h.2.choose else 0
    have hgsupp : ∀ x, ¬ (∀ T ∈ U, x ∈ T) → g x = 0 := fun x hx =>
      dif_neg fun h => hx h.1
    have hgconst : ∀ x y, (∀ T ∈ U, x ∈ T) → (∀ T ∈ U, y ∈ T) →
        (∀ R ∈ B, x ∈ R ↔ y ∈ R) → g x = g y := by
      intro x y hx hy hxy
      have hiff : P x ↔ P y := by
        constructor
        · rintro ⟨_, z, hzU, hzS, hxz⟩
          exact ⟨hy, z, hzU, hzS, fun R hR => (hxy R hR).symm.trans (hxz R hR)⟩
        · rintro ⟨_, z, hzU, hzS, hyz⟩
          exact ⟨hx, z, hzU, hzS, fun R hR => (hxy R hR).trans (hyz R hR)⟩
      by_cases hpx : P x
      · have hpy : P y := hiff.mp hpx
        dsimp only [g]
        rw [dif_pos hpx, dif_pos hpy]
        obtain ⟨hzxU, hzxS, hzxB⟩ := hpx.2.choose_spec
        obtain ⟨hzyU, hzyS, hzyB⟩ := hpy.2.choose_spec
        refine hconst _ _ hzxU hzyU fun R hR => ?_
        rcases mem_insert.mp hR with rfl | hRB
        · exact iff_of_false hzxS hzyS
        · exact ((hzxB R hRB).symm.trans (hxy R hRB)).trans (hzyB R hRB)
      · dsimp only [g]
        rw [dif_neg hpx, dif_neg (mt hiff.mpr hpx)]
    have hgsum : ∑ i, ∑ j, g (p i j) = 0 := ih hB U hU g hgsupp hgconst
    let h : V → ZMod 2 := fun x => f x + g x
    have hhsupp : ∀ x, ¬ ((∀ T ∈ U, x ∈ T) ∧ x ∈ S) → h x = 0 := by
      intro x hx
      dsimp only [h]
      by_cases hxU : ∀ T ∈ U, x ∈ T
      · have hxS : x ∉ S := fun hS => hx ⟨hxU, hS⟩
        have hpx : P x := ⟨hxU, x, hxU, hxS, fun _ _ => Iff.rfl⟩
        dsimp only [g]
        rw [dif_pos hpx]
        obtain ⟨hzU, hzS, hzB⟩ := hpx.2.choose_spec
        have hfx : f x = f hpx.2.choose := by
          refine hconst x _ hxU hzU fun R hR => ?_
          rcases mem_insert.mp hR with rfl | hRB
          · exact iff_of_false hxS hzS
          · exact hzB R hRB
        rw [hfx, zmod_two_double]
      · rw [hsupp x hxU, hgsupp x hxU, add_zero]
    have hhconst : ∀ x y, (∀ T ∈ U, x ∈ T) → x ∈ S → (∀ T ∈ U, y ∈ T) → y ∈ S →
        (∀ R ∈ B, x ∈ R ↔ y ∈ R) → h x = h y := by
      intro x y hxU hxS hyU hyS hxy
      dsimp only [h]
      have hfx : f x = f y := by
        refine hconst x y hxU hyU fun R hR => ?_
        rcases mem_insert.mp hR with rfl | hRB
        · exact iff_of_true hxS hyS
        · exact hxy R hRB
      rw [hfx, hgconst x y hxU hyU hxy]
    have hhsum : ∑ i, ∑ j, h (p i j) = 0 := by
      cases U with
      | none =>
        refine ih hB (some S) (by simpa using hSA) h ?_ ?_
        · intro x hx
          exact hhsupp x fun h => hx (by simpa using h.2)
        · intro x y hx hy hxy
          exact hhconst x y (by simp) (by simpa using hx) (by simp) (by simpa using hy) hxy
      | some T₀ =>
        have hT₀ : T₀ ∈ A := hU T₀ rfl
        by_cases hne : (T₀ ∩ S).Nonempty
        · refine ih hB (some (T₀ ∩ S)) (by simpa using hi T₀ hT₀ S hSA hne) h ?_ ?_
          · intro x hx
            exact hhsupp x fun ⟨hxT, hxS⟩ =>
              hx (by simpa [mem_inter] using ⟨by simpa using hxT, hxS⟩)
          · intro x y hx hy hxy
            have hx' : x ∈ T₀ ∧ x ∈ S := mem_inter.mp (by simpa using hx)
            have hy' : y ∈ T₀ ∧ y ∈ S := mem_inter.mp (by simpa using hy)
            exact hhconst x y (by simpa using hx'.1) hx'.2 (by simpa using hy'.1) hy'.2 hxy
        · have hh0 : ∀ x, h x = 0 := fun x =>
            hhsupp x fun ⟨hxT, hxS⟩ => hne ⟨x, mem_inter.mpr ⟨by simpa using hxT, hxS⟩⟩
          simp [hh0]
    have hfg : ∀ x, f x = g x + h x := fun x => by
      dsimp only [h]
      rw [add_left_comm, zmod_two_double, add_zero]
    simp_rw [hfg, sum_add_distrib]
    rw [hgsum, hhsum, add_zero]

omit [Fintype V] [DecidableEq I] in
/-- Show that the sum `∑ i, ∑ j, f (p i j)` is zero. -/
theorem shore_parity (A : Finset (Finset V)) (p : I → Fin 4 → V)
    (hi : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty → S ∩ T ∈ A)
    (he : ∀ S ∈ A, (∑ i, ∑ j, if p i j ∈ S then (1 : ZMod 2) else 0) = 0)
    (f : V → ZMod 2) (hf : ∀ x y, (∀ S ∈ A, (x ∈ S ↔ y ∈ S)) → f x = f y) :
    ∑ i, ∑ j, f (p i j) = 0 := by
  exact shore_parity_aux A p hi he A Subset.rfl none (by simp) f (by simp)
    (fun x y _ _ => hf x y)

#print axioms shore_parity

end RailBridge.Uniform
