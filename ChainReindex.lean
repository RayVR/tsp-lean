import ChainMass

/-!
A bijection between two index sets that keeps chain lengths equal gives the same mass.
This identity shows that a merge at a new index gives the same mass as a merge at `j`.
When each chain in a set has length `0`, the mass is equal to the coefficient for `0`.
-/

namespace ChainMass
open Finset

/-- A bijection between two index sets that keeps chain lengths equal gives the same mass. -/
theorem mass_reindex {A B : Type} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (t : Finset B) (q : A → ℕ) (r : B → ℕ) (f : A → B)
    (hf : Set.BijOn f ↑s ↑t)
    (hq : ∀ i ∈ s, q i = r (f i)) :
    mass s q = mass t r := by
  have hst : s.image f = t := by
    ext b
    simp only [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hf.mapsTo ha
    · intro hb
      obtain ⟨a, ha, rfl⟩ := hf.surjOn hb
      exact ⟨a, ha, rfl⟩
  have hcard : s.card = t.card := by
    rw [← hst, card_image_of_injOn hf.injOn]
  unfold mass
  refine Finset.sum_nbij (fun u => u.image f) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_powerset, ← hst]
    exact image_subset_image (mem_powerset.mp hu)
  · intro u₁ hu₁ u₂ hu₂ hEq
    dsimp only at hEq
    have h₁ : u₁ ⊆ s := mem_powerset.mp (mem_coe.mp hu₁)
    have h₂ : u₂ ⊆ s := mem_powerset.mp (mem_coe.mp hu₂)
    ext a
    constructor
    · intro ha
      have hfa : f a ∈ u₂.image f := by
        rw [← hEq]
        exact mem_image_of_mem f ha
      obtain ⟨b, hb, hba⟩ := mem_image.mp hfa
      have hab : b = a := hf.injOn (h₂ hb) (h₁ ha) hba
      rwa [← hab]
    · intro ha
      have hfa : f a ∈ u₁.image f := by
        rw [hEq]
        exact mem_image_of_mem f ha
      obtain ⟨b, hb, hba⟩ := mem_image.mp hfa
      have hab : b = a := hf.injOn (h₁ hb) (h₂ ha) hba
      rwa [← hab]
  · intro v hv
    have hv' : v ⊆ t := mem_powerset.mp (mem_coe.mp hv)
    refine ⟨s.filter (fun a => f a ∈ v),
      mem_coe.mpr (mem_powerset.mpr (filter_subset _ _)), ?_⟩
    ext b
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨a, ⟨_, hav⟩, rfl⟩
      exact hav
    · intro hb
      obtain ⟨a, ha, rfl⟩ := hf.surjOn (hv' hb)
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · intro u hu
    have hu' : u ⊆ s := mem_powerset.mp hu
    have hinj : Set.InjOn f (u : Set A) := hf.injOn.mono (coe_subset.mpr hu')
    rw [hcard, card_image_of_injOn hinj,
      prod_image (fun a ha b hb h => hinj ha hb h)]
    congr 1
    refine prod_congr rfl ?_
    intro i hi
    rw [hq i (hu' hi)]

/-- A merge at a new index gives the same mass as a merge at `j`. -/
theorem mass_merge {A : Type} [DecidableEq A] (s : Finset A) (q : A → ℕ)
    {i j k : A} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hk : k ∉ s)
    (hqk : q k = q i + q j + 1) :
    mass (insert k ((s.erase i).erase j)) q = mass (s.erase i) (merge q i j) := by
  have _ := hi
  let f : A → A := fun x => if x = k then j else x
  refine mass_reindex (insert k ((s.erase i).erase j)) (s.erase i) q (merge q i j) f ?_ ?_
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [mem_coe, mem_insert, mem_erase] at hx ⊢
      rcases hx with hxk | ⟨hxj, hxi, hxs⟩
      · simp [f, hxk, hj, hij.symm]
      · have hxk : x ≠ k := fun h => hk (h ▸ hxs)
        simp [f, hxk, hxi, hxs]
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_erase] at hx hy
      rcases hx with hxk | ⟨hxj, _, hxs⟩ <;> rcases hy with hyk | ⟨hyj, _, hys⟩
      · rw [hxk, hyk]
      · have hyk : y ≠ k := fun h => hk (h ▸ hys)
        simp [f, hxk, hyk] at hxy
        exact absurd hxy.symm hyj
      · have hxk : x ≠ k := fun h => hk (h ▸ hxs)
        simp [f, hxk, hyk] at hxy
        exact absurd hxy hxj
      · have hxk : x ≠ k := fun h => hk (h ▸ hxs)
        have hyk : y ≠ k := fun h => hk (h ▸ hys)
        simpa [f, hxk, hyk] using hxy
    · intro y hy
      simp only [mem_coe, mem_erase] at hy
      by_cases hyj : y = j
      · refine ⟨k, ?_, ?_⟩
        · simp only [mem_coe, mem_insert, true_or]
        · simp [f, hyj]
      · have hyk : y ≠ k := fun h => hk (h ▸ hy.2)
        refine ⟨y, ?_, ?_⟩
        · simp only [mem_coe, mem_insert, mem_erase]
          exact Or.inr ⟨hyj, hy.1, hy.2⟩
        · simp [f, hyk]
  · intro x hx
    simp only [mem_insert, mem_erase] at hx
    rcases hx with hxk | ⟨hxj, _, hxs⟩
    · subst hxk
      dsimp only [f]
      rw [if_pos rfl, merge, Function.update_self, hqk]
    · have hxk : x ≠ k := fun h => hk (h ▸ hxs)
      simp [f, hxk, merge, hxj]

/-- When each chain in `s` has length `0`, the mass is equal to `coeff s.card 0`. -/
theorem mass_unit {A : Type} (s : Finset A) (q : A → ℕ)
    (hq : ∀ i ∈ s, q i = 0) :
    mass s q = coeff s.card 0 := by
  unfold mass
  rw [Finset.sum_eq_single (∅ : Finset A)]
  · simp
  · intro u hu hu_ne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hu_ne
    have his : i ∈ s := mem_powerset.mp hu hi
    have hprod : (∏ x ∈ u, (q x : ℝ)) = 0 :=
      Finset.prod_eq_zero hi (by simp [hq i his])
    simp [hprod]
  · intro h
    exact absurd (empty_mem_powerset s) h

#print axioms mass_reindex
#print axioms mass_merge
#print axioms mass_unit

end ChainMass
