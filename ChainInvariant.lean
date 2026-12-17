import ChainMarks
import ChainMoment

/-!
Each symmetry of `τ` keeps the components, the free vertices, and the chain lengths the same.
Each symmetry keeps `sideMoment` equal.
A symmetry that keeps each mark fixed keeps `Rooted` valid.
-/

namespace TerminalChains
open Finset OddConditioning ChainMass

section BasicInvariance

variable {V : Type} [DecidableEq V] {τ : V → V} {σ : Equiv.Perm V}

private theorem respects_image (hσ : σ ∈ symmetry τ) (S : Finset (V × V)) (f : V → Bool) :
    Respects τ (S.image (σ.prodCongr σ)) f ↔ Respects τ S (f ∘ σ) := by
  constructor
  · intro hf
    refine ⟨fun x => ?_, fun e he => ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, hσ x]
      exact hf.1 (σ x)
    · exact hf.2 (σ.prodCongr σ e) (mem_image_of_mem _ he)
  · intro hf
    refine ⟨fun y => ?_, fun e he => ?_⟩
    · have hy := hf.1 (σ.symm y)
      rw [Function.comp_apply, Function.comp_apply, hσ (σ.symm y), σ.apply_symm_apply] at hy
      exact hy
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      exact hf.2 p hp

private theorem linked_image (hσ : σ ∈ symmetry τ) (S : Finset (V × V)) (u v : V) :
    Linked τ (S.image (σ.prodCongr σ)) (σ u) (σ v) ↔ Linked τ S u v := by
  constructor
  · intro h g hg
    have hf : Respects τ (S.image (σ.prodCongr σ)) (g ∘ σ.symm) := by
      rw [respects_image hσ]
      have hcomp : (g ∘ σ.symm) ∘ σ = g := by
        funext x
        simp
      rwa [hcomp]
    have huv := h (g ∘ σ.symm) hf
    simpa using huv
  · intro h f hf
    exact h (f ∘ σ) ((respects_image hσ S f).mp hf)

/-- A symmetry that keeps each mark fixed keeps `Rooted` valid on the image of `S`. -/
theorem Rooted.image {A : Finset V} {S : Finset (V × V)}
    (hR : Rooted τ A S) (hσ : σ ∈ symmetry τ) (hA : ∀ a ∈ A, σ a = a) :
    Rooted τ A (S.image (σ.prodCongr σ)) := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  obtain ⟨a, ha, hlink⟩ := hR p hp
  refine ⟨a, ha, ?_⟩
  rw [← hA a ha]
  exact (linked_image hσ S a p.1).mpr hlink

private theorem covered_image (σ : Equiv.Perm V) (S : Finset (V × V)) :
    covered (S.image (σ.prodCongr σ)) = (covered S).image σ := by
  simp only [covered, image_union, image_image]
  rfl

private theorem free_image (σ : Equiv.Perm V) (S : Finset (V × V)) (B : Finset V) :
    free (S.image (σ.prodCongr σ)) (B.image σ) = (free S B).image σ := by
  ext y
  simp only [free, covered_image, mem_sdiff, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hnc⟩
    refine ⟨x, ⟨hx, fun hc => hnc ⟨x, hc, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hnc⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    exact hnc (σ.injective hzx ▸ hz)

private theorem isMatching_image (σ : Equiv.Perm V) (S : Finset (V × V)) :
    IsMatching (S.image (σ.prodCongr σ)) ↔ IsMatching S := by
  refine ⟨fun h => ?_, matching_perm σ S⟩
  have h' := matching_perm σ.symm _ h
  rw [image_image, show σ.symm.prodCongr σ.symm ∘ σ.prodCongr σ = id by
    funext x; cases x; simp, image_id] at h'
  exact h'

private theorem tips_image (hσ : σ ∈ symmetry τ) (B : Finset V) :
    tips τ (B.image σ) = (tips τ B).image σ := by
  ext y
  simp only [tips, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hfix⟩
    refine ⟨x, ⟨hx, σ.injective ?_⟩, rfl⟩
    rw [hσ x, hfix]
  · rintro ⟨x, ⟨hx, hfix⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [← hσ x, hfix]

end BasicInvariance

section SideMomentInvariance

variable {V : Type} [DecidableEq V] [Fintype V] {τ : V → V} {σ : Equiv.Perm V}

private theorem part_image (hσ : σ ∈ symmetry τ) (S : Finset (V × V)) (u : V) :
    part τ (S.image (σ.prodCongr σ)) (σ u) = (part τ S u).image σ := by
  ext y
  simp only [mem_part, mem_image]
  constructor
  · intro hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    have hy' : Linked τ (S.image (σ.prodCongr σ)) (σ u) (σ (σ.symm y)) := by
      simpa using hy
    exact (linked_image hσ S u (σ.symm y)).mp hy'
  · rintro ⟨x, hx, rfl⟩
    exact (linked_image hσ S u x).mpr hx

theorem valid_image (hσ : σ ∈ symmetry τ) (S : Finset (V × V)) :
    Valid τ (S.image (σ.prodCongr σ)) ↔ Valid τ S := by
  constructor
  · intro h
    refine ⟨(isMatching_image σ S).mp h.1, fun u => ?_⟩
    have hne := h.2 (σ u)
    rw [part_image hσ, free_image] at hne
    exact Finset.image_nonempty.mp hne
  · intro h
    refine ⟨(isMatching_image σ S).mpr h.1, fun w => ?_⟩
    have hne : (free S (part τ S (σ.symm w))).Nonempty := h.2 (σ.symm w)
    have himg : ((free S (part τ S (σ.symm w))).image σ).Nonempty := hne.image σ
    rw [← free_image, ← part_image hσ, σ.apply_symm_apply] at himg
    exact himg

private theorem parts_image (hσ : σ ∈ symmetry τ) (S : Finset (V × V)) :
    parts τ (S.image (σ.prodCongr σ)) = (parts τ S).image (Finset.image σ) := by
  ext C
  simp only [parts, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨part τ S (σ.symm w), ⟨σ.symm w, rfl⟩, ?_⟩
    rw [← part_image hσ, σ.apply_symm_apply]
  · rintro ⟨B, ⟨u, rfl⟩, rfl⟩
    exact ⟨σ u, part_image hσ S u⟩

private theorem pairs_image (hσ : σ ∈ symmetry τ) (S : Finset (V × V)) :
    pairs τ (S.image (σ.prodCongr σ)) = (pairs τ S).image (Finset.image σ) := by
  ext C
  simp only [pairs, parts_image hσ, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, htips⟩
    rw [tips_image hσ, image_eq_empty] at htips
    exact ⟨B, ⟨hB, htips⟩, rfl⟩
  · rintro ⟨B, ⟨hB, htips⟩, rfl⟩
    refine ⟨⟨B, hB, rfl⟩, ?_⟩
    rw [tips_image hσ, htips, image_empty]

/-- Each symmetry of `τ` keeps `sideMoment` equal on the image of `S`. -/
theorem sideMoment_image (hσ : σ ∈ symmetry τ) (p : ℕ) (S : Finset (V × V)) :
    sideMoment τ p (S.image (σ.prodCongr σ)) = sideMoment τ p S := by
  by_cases hs : Valid τ S
  · have hs' : Valid τ (S.image (σ.prodCongr σ)) := (valid_image hσ S).mpr hs
    rw [sideMoment_valid p hs', sideMoment_valid p hs]
    congr 1
    symm
    refine mass_reindex (pairs τ S) (pairs τ (S.image (σ.prodCongr σ))) len len (Finset.image σ) ?_ ?_
    · rw [pairs_image hσ]
      refine ⟨?_, ?_, ?_⟩
      · intro B hB
        exact mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hB))
      · intro B₁ _ B₂ _ hEq
        exact Finset.image_injective σ.injective hEq
      · intro C hC
        obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hC)
        exact ⟨B, mem_coe.mpr hB, rfl⟩
    · intro B _
      simp only [len, card_image_of_injective B σ.injective]
  · have hs' : ¬ Valid τ (S.image (σ.prodCongr σ)) := mt (valid_image hσ S).mp hs
    rw [sideMoment_invalid p hs', sideMoment_invalid p hs]

end SideMomentInvariance

#print axioms Rooted.image
#print axioms sideMoment_image

end TerminalChains
