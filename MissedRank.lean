import JointRankLaw

/-!
# Missed parts and vertex contraction

Count the parts of `f` that miss `U`. This count bounds the rank after contraction of `U`.
A map that sends `U` to one vertex gives an exact label count.
-/

namespace RailBridge

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The parts of `f` disjoint from `U` bound the adjusted label count of `h`. -/
theorem missed_parts_rank (f h : V → V) (U : Finset V)
    (hcoarse : ∀ i j, f i = f j → h i = h j)
    (hU : ∀ i ∈ U, ∀ j ∈ U, h i = h j) :
    (univ.image h).card - 1 + (if U = ∅ then 1 else 0) ≤
      ((univ.image f).filter fun j => Disjoint (univ.filter fun v => f v = j) U).card := by
  classical
  let rep : V → V := fun y =>
    if hy : ∃ v : V, h v = y then f hy.choose else y
  have hrep_inj : ∀ y₁ ∈ univ.image h, ∀ y₂ ∈ univ.image h, rep y₁ = rep y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hex₁ : ∃ v : V, h v = y₁ := by
      obtain ⟨v, -, hv⟩ := mem_image.mp hy₁
      exact ⟨v, hv⟩
    have hex₂ : ∃ v : V, h v = y₂ := by
      obtain ⟨v, -, hv⟩ := mem_image.mp hy₂
      exact ⟨v, hv⟩
    simp only [rep, dif_pos hex₁, dif_pos hex₂] at heq
    rw [← hex₁.choose_spec, ← hex₂.choose_spec]
    exact hcoarse _ _ heq
  by_cases hUempty : U = ∅
  · subst hUempty
    have hpos : 0 < (univ.image h).card :=
      card_pos.mpr (univ_nonempty.image h)
    have hfilter :
        ((univ.image f).filter fun j => Disjoint (univ.filter fun v => f v = j) ∅) =
          univ.image f := by
      ext j
      simp
    rw [if_pos rfl, hfilter, Nat.sub_add_cancel hpos]
    refine card_le_card_of_injOn rep ?_ hrep_inj
    intro y hy
    have hex : ∃ v : V, h v = y := by
      obtain ⟨v, -, hv⟩ := mem_image.mp hy
      exact ⟨v, hv⟩
    simp only [rep, dif_pos hex]
    exact mem_image_of_mem f (mem_univ _)
  · rw [if_neg hUempty, Nat.add_zero]
    obtain ⟨u₀, hu₀⟩ := nonempty_iff_ne_empty.mpr hUempty
    have hmem : h u₀ ∈ univ.image h := mem_image_of_mem h (mem_univ u₀)
    rw [← card_erase_of_mem hmem]
    refine card_le_card_of_injOn rep ?_ ?_
    · intro y hy
      have hne : y ≠ h u₀ := (mem_erase.mp hy).1
      have hyimg : y ∈ univ.image h := (mem_erase.mp hy).2
      have hex : ∃ v : V, h v = y := by
        obtain ⟨v, -, hv⟩ := mem_image.mp hyimg
        exact ⟨v, hv⟩
      simp only [rep, dif_pos hex]
      refine mem_filter.mpr ⟨mem_image_of_mem f (mem_univ _), ?_⟩
      refine disjoint_left.mpr fun w hw hwU => ?_
      have hfw : f w = f hex.choose := (mem_filter.mp hw).2
      have hhw : h w = y := (hcoarse _ _ hfw).trans hex.choose_spec
      exact hne (hhw.symm.trans (hU w hwU u₀ hu₀))
    · intro y₁ hy₁ y₂ hy₂ heq
      exact hrep_inj y₁ (mem_erase.mp hy₁).2 y₂ (mem_erase.mp hy₂).2 heq

/-- One map sends all vertices in `U` to one label and keeps `Fintype.card V - U.card` extra labels. -/
theorem contract_count (U : Finset V) :
    ∃ f : V → V, (∀ i ∈ U, ∀ j ∈ U, f i = f j) ∧
    ((univ.image f).card - 1 : ℕ) + (if U = ∅ then 1 else 0) = Fintype.card V - U.card := by
  by_cases hUempty : U = ∅
  · subst hUempty
    refine ⟨id, by simp, ?_⟩
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    simp only [image_id, card_univ, card_empty, Nat.sub_zero, if_pos rfl]
    exact Nat.sub_add_cancel hpos
  · obtain ⟨u₀, hu₀⟩ := nonempty_iff_ne_empty.mpr hUempty
    let f : V → V := fun v => if v ∈ U then u₀ else v
    refine ⟨f, ?_, ?_⟩
    · intro i hi j hj
      simp [f, hi, hj]
    · have himg : univ.image f = insert u₀ (univ \ U) := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_sdiff]
        constructor
        · rintro ⟨v, rfl⟩
          by_cases hv : v ∈ U
          · left
            simp [f, hv]
          · right
            simp [f, hv]
        · rintro (hx | hx)
          · exact ⟨u₀, by simp [f, hu₀, hx]⟩
          · exact ⟨x, by simp [f, hx]⟩
      have hnotmem : u₀ ∉ univ \ U := by simp [hu₀]
      rw [if_neg hUempty, Nat.add_zero, himg, card_insert_of_not_mem hnotmem,
        card_sdiff (subset_univ U), card_univ, Nat.add_sub_cancel]

#print axioms missed_parts_rank
#print axioms contract_count

end RailBridge
