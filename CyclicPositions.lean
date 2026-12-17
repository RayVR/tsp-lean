import OrderedCycle
import Mathlib.Data.Fintype.Card

/-!
# Cyclic positions from a strict order

Each vertex has a position equal to the count of vertices that have a lower value.
For an injective map to `ℕ`, the cyclic successor increases this position by one modulo the vertex count.
-/

namespace OrderedCycle

variable {V : Type*} [Fintype V]

/-- The count of vertices that have a value less than the value of `u`. -/
def beforeCount (f : V → ℕ) (u : V) : ℕ :=
  (Finset.univ.filter fun v => f v < f u).card

/-- Each vertex has less than `Fintype.card V` vertices before it. -/
theorem beforeCount_lt (f : V → ℕ) (u : V) : beforeCount f u < Fintype.card V := by
  have hss : (Finset.univ.filter fun v => f v < f u) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hu : u ∈ Finset.univ.filter fun v => f v < f u := by
      rw [heq]
      exact Finset.mem_univ u
    simp at hu
  simpa [beforeCount] using Finset.card_lt_card hss

private theorem beforeCount_lt_beforeCount_of_lt (f : V → ℕ) {u v : V} (huv : f u < f v) :
    beforeCount f u < beforeCount f v := by
  have hss :
      (Finset.univ.filter fun w => f w < f u) ⊂ (Finset.univ.filter fun w => f w < f v) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 huv⟩
  exact Finset.card_lt_card hss

theorem lt_iff_beforeCount_lt (f : V → ℕ) (u v : V) :
    f u < f v ↔ beforeCount f u < beforeCount f v := by
  constructor
  · exact beforeCount_lt_beforeCount_of_lt f
  · intro h
    rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hbc : beforeCount f u = beforeCount f v := by
        simp [beforeCount, heq]
      exact lt_irrefl _ (hbc ▸ h)
    · exact False.elim (lt_asymm h (beforeCount_lt_beforeCount_of_lt f hgt))

/-- An injective map to `ℕ` gives an injective `beforeCount` map. -/
theorem beforeCount_injective (f : V → ℕ) (hf : Function.Injective f) :
    Function.Injective (beforeCount f) := by
  intro u v huv
  rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
  · exact False.elim (ne_of_lt (beforeCount_lt_beforeCount_of_lt f hlt) huv)
  · exact hf heq
  · exact False.elim (ne_of_gt (beforeCount_lt_beforeCount_of_lt f hgt) huv)

private theorem beforeCount_surj (f : V → ℕ) (hf : Function.Injective f)
    {k : ℕ} (hk : k < Fintype.card V) : ∃ w : V, beforeCount f w = k := by
  let g : V → Fin (Fintype.card V) := fun u => ⟨beforeCount f u, beforeCount_lt f u⟩
  have hginj : Function.Injective g := by
    intro u v huv
    exact beforeCount_injective f hf (congrArg Fin.val huv)
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, (Fintype.card_fin _).symm⟩
  obtain ⟨w, hw⟩ := hgbij.2 ⟨k, hk⟩
  exact ⟨w, congrArg Fin.val hw⟩

/-- The vertex `v` is the cyclic successor of `u` if and only if its position increases by one modulo `Fintype.card V`. -/
theorem next_position (f : V → ℕ) (hf : Function.Injective f) (hn : 2 ≤ Fintype.card V) (u v : V) :
    next f u v ↔ beforeCount f v = (beforeCount f u + 1) % Fintype.card V := by
  have ha : beforeCount f u < Fintype.card V := beforeCount_lt f u
  have hb : beforeCount f v < Fintype.card V := beforeCount_lt f v
  have hbet : ∀ w : V,
      Between (f u) (f w) (f v) ↔ Between (beforeCount f u) (beforeCount f w) (beforeCount f v) := by
    intro w
    simp only [Between, lt_iff_beforeCount_lt f]
  have hnext : next f u v ↔
      beforeCount f u ≠ beforeCount f v ∧
        ∀ c < Fintype.card V, ¬Between (beforeCount f u) c (beforeCount f v) := by
    constructor
    · rintro ⟨huv, hno⟩
      refine ⟨(beforeCount_injective f hf).ne huv, ?_⟩
      intro c hc hbc
      obtain ⟨w, rfl⟩ := beforeCount_surj f hf hc
      exact hno w ((hbet w).mpr hbc)
    · rintro ⟨huv, hno⟩
      refine ⟨fun h => huv (congrArg (beforeCount f) h), ?_⟩
      intro w hbw
      exact hno (beforeCount f w) (beforeCount_lt f w) ((hbet w).mp hbw)
  rw [hnext]
  set n := Fintype.card V
  set a := beforeCount f u
  set b := beforeCount f v
  by_cases hwrap : a + 1 < n
  · rw [Nat.mod_eq_of_lt hwrap]
    constructor
    · rintro ⟨hab, hno⟩
      rcases lt_trichotomy b (a + 1) with hlt | heq | hgt
      · exfalso
        apply hno (a + 1) hwrap
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact heq
      · exfalso
        apply hno (a + 1) hwrap
        exact Or.inl ⟨by omega, hgt⟩
    · intro hb_eq
      refine ⟨by omega, ?_⟩
      intro c hc hbc
      simp only [Between] at hbc
      omega
  · have ha_eq : a + 1 = n := by omega
    rw [ha_eq, Nat.mod_self]
    constructor
    · rintro ⟨hab, hno⟩
      rcases Nat.eq_zero_or_pos b with hzero | hpos
      · exact hzero
      · exfalso
        apply hno 0 (by omega)
        exact Or.inr (Or.inl ⟨hpos, by omega⟩)
    · intro hb_eq
      refine ⟨by omega, ?_⟩
      intro c hc hbc
      simp only [Between] at hbc
      omega

#print axioms beforeCount_lt
#print axioms beforeCount_injective
#print axioms next_position

end OrderedCycle
