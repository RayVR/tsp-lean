import Mathlib.Data.Finset.Card

/-!
# Label values at equality

Two label functions `a` and `b` connect a finite set `Z`.
The two functions give at most `Z.card + 1` different values in total.
At equality, each integer function on `Z` is a sum of a function of `a` and a function of `b`.
-/

namespace RailBridge.Uniform
open Finset

variable {V J : Type} [DecidableEq V] [DecidableEq J]

private lemma extend_left {W : Finset J} {a b : J → V} {p : J → ℤ} {y : J}
    (hyW : y ∉ W) (hay : a y ∈ W.image a)
    (hbd : (W.image a).card + (W.image b).card ≤ W.card + 1)
    (hval : (W.image a).card + (W.image b).card = W.card + 1 →
      ∃ u v : V → ℤ, ∀ z ∈ W, p z = u (a z) + v (b z)) :
    ((insert y W).image a).card + ((insert y W).image b).card ≤ (insert y W).card + 1 ∧
      (((insert y W).image a).card + ((insert y W).image b).card = (insert y W).card + 1 →
        ∃ u v : V → ℤ, ∀ z ∈ insert y W, p z = u (a z) + v (b z)) := by
  have hcard : (insert y W).card = W.card + 1 := card_insert_of_not_mem hyW
  have ha : ((insert y W).image a).card = (W.image a).card := by
    rw [image_insert, insert_eq_of_mem hay]
  by_cases hby : b y ∈ W.image b
  · have hb : ((insert y W).image b).card = (W.image b).card := by
      rw [image_insert, insert_eq_of_mem hby]
    exact ⟨by omega, fun heq => by omega⟩
  · have hb : ((insert y W).image b).card = (W.image b).card + 1 := by
      rw [image_insert, card_insert_of_not_mem hby]
    refine ⟨by omega, fun heq => ?_⟩
    obtain ⟨u, v, huv⟩ := hval (by omega)
    refine ⟨u, Function.update v (b y) (p y - u (a y)), fun z hz => ?_⟩
    rcases mem_insert.mp hz with rfl | hzW
    · simp only [Function.update_self]
      omega
    · have hne : b z ≠ b y := fun h => hby (h ▸ mem_image_of_mem b hzW)
      rw [Function.update_of_ne hne]
      exact huv z hzW

private lemma linked_values_step (Z : Finset J) (a b : J → V)
    (h : ∀ W : Finset J, W.Nonempty → W ⊂ Z →
      ∃ x ∈ W, ∃ y ∈ Z, y ∉ W ∧ (a x = a y ∨ b x = b y))
    (p : J → ℤ) :
    ∀ k : ℕ, ∀ W : Finset J, W ⊆ Z → Z.card - W.card = k → W.Nonempty →
      (W.image a).card + (W.image b).card ≤ W.card + 1 →
      ((W.image a).card + (W.image b).card = W.card + 1 →
        ∃ u v : V → ℤ, ∀ z ∈ W, p z = u (a z) + v (b z)) →
      (Z.image a).card + (Z.image b).card ≤ Z.card + 1 ∧
      ((Z.image a).card + (Z.image b).card = Z.card + 1 →
        ∃ u v : V → ℤ, ∀ z ∈ Z, p z = u (a z) + v (b z)) := by
  intro k
  induction k with
  | zero =>
    intro W hWZ hdiff _ hbd hval
    have hEq : W = Z := eq_of_subset_of_card_le hWZ (by omega)
    subst hEq
    exact ⟨hbd, hval⟩
  | succ k ih =>
    intro W hWZ hdiff hWne hbd hval
    have hne : W ≠ Z := by
      rintro rfl
      omega
    obtain ⟨x, hxW, y, hyZ, hyW, hxy⟩ := h W hWne (hWZ.ssubset_of_ne hne)
    have hsub : insert y W ⊆ Z := insert_subset hyZ hWZ
    have hcard : (insert y W).card = W.card + 1 := card_insert_of_not_mem hyW
    have hstep :
        ((insert y W).image a).card + ((insert y W).image b).card ≤ (insert y W).card + 1 ∧
          (((insert y W).image a).card + ((insert y W).image b).card = (insert y W).card + 1 →
            ∃ u v : V → ℤ, ∀ z ∈ insert y W, p z = u (a z) + v (b z)) := by
      rcases hxy with ha | hb
      · exact extend_left hyW (ha ▸ mem_image_of_mem a hxW) hbd hval
      · have hswap := extend_left (a := b) (b := a) (p := p) hyW (hb ▸ mem_image_of_mem b hxW)
          (by omega) fun heq => by
            obtain ⟨u, v, huv⟩ := hval (by omega)
            exact ⟨v, u, fun z hz => by rw [Int.add_comm]; exact huv z hz⟩
        refine ⟨by omega, fun heq => ?_⟩
        obtain ⟨v, u, hvu⟩ := hswap.2 (by omega)
        exact ⟨u, v, fun z hz => by rw [Int.add_comm]; exact hvu z hz⟩
    exact ih (insert y W) hsub (by omega) (insert_nonempty y W) hstep.1 hstep.2

/-- Count the labels and give the representation at equality. -/
theorem linked_values (Z : Finset J) (a b : J → V)
    (h : ∀ W : Finset J, W.Nonempty → W ⊂ Z →
      ∃ x ∈ W, ∃ y ∈ Z, y ∉ W ∧ (a x = a y ∨ b x = b y))
    (p : J → ℤ) :
    (Z.image a).card + (Z.image b).card ≤ Z.card + 1 ∧
      ((Z.image a).card + (Z.image b).card = Z.card + 1 →
        ∃ u v : V → ℤ, ∀ z ∈ Z, p z = u (a z) + v (b z)) := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  · refine linked_values_step Z a b h p (Z.card - ({z₀} : Finset J).card) {z₀}
      (singleton_subset_iff.mpr hz₀) rfl (singleton_nonempty z₀) (by simp) fun _ => ?_
    exact ⟨fun _ => p z₀, fun _ => 0, by simp⟩

theorem linked_count (Z : Finset J) (a b : J → V)
    (hc : ∀ W : Finset J, W.Nonempty → W ⊂ Z →
      ∃ x ∈ W, ∃ y ∈ Z, y ∉ W ∧ (a x = a y ∨ b x = b y)) :
    (Z.image a).card + (Z.image b).card ≤ Z.card + 1 :=
  (linked_values Z a b hc (fun _ => 0)).1

#print axioms linked_values
#print axioms linked_count

end RailBridge.Uniform
