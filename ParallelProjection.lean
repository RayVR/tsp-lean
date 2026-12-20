import JoinRank

/-!
# Projection of parallel matchings

Each parallel copy goes to its base edge.
If two matchings select different copies of one base edge, the connector gets one copy of that edge.
The total cost does not increase.
-/

namespace RailBridge

open Finset

private theorem fst_injOn_matching {V E K : Type}
    (d : E → V × V) (A : Finset (E × K))
    (ha : ∀ v, ∃! e, e ∈ A ∧ ((d e.1).1 = v ∨ (d e.1).2 = v)) :
    Set.InjOn Prod.fst (A : Set (E × K)) := by
  intro x hx y hy hxy
  obtain ⟨e, -, huniq⟩ := ha (d x.1).1
  have hx' : x = e := huniq x ⟨hx, Or.inl rfl⟩
  have hy' : y = e := huniq y ⟨hy, Or.inl (by rw [hxy])⟩
  exact hx'.trans hy'.symm

private theorem image_matching {V E K : Type} [DecidableEq E]
    (d : E → V × V) (A : Finset (E × K))
    (ha : ∀ v, ∃! e, e ∈ A ∧ ((d e.1).1 = v ∨ (d e.1).2 = v)) :
    ∀ v, ∃! e, e ∈ A.image Prod.fst ∧ ((d e).1 = v ∨ (d e).2 = v) := by
  intro v
  obtain ⟨p, ⟨hpA, hpv⟩, huniq⟩ := ha v
  refine ⟨p.1, ⟨mem_image_of_mem Prod.fst hpA, hpv⟩, ?_⟩
  rintro e ⟨he, hev⟩
  obtain ⟨q, hqA, rfl⟩ := mem_image.mp he
  exact congrArg Prod.fst (huniq q ⟨hqA, hev⟩)

private theorem sum_symmDiff_add_two_inter {α : Type} [DecidableEq α]
    (X Y : Finset α) (f : α → ℕ) :
    (∑ x ∈ symmDiff X Y, f x) + 2 * ∑ x ∈ X ∩ Y, f x =
      (∑ x ∈ X, f x) + ∑ x ∈ Y, f x := by
  have hXY : Disjoint (X \ Y) (Y \ X) := by
    rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hsymm : symmDiff X Y = (X \ Y) ∪ (Y \ X) := by
    rw [symmDiff_def, sup_eq_union]
  have hX : (∑ x ∈ X \ Y, f x) + ∑ x ∈ X ∩ Y, f x = ∑ x ∈ X, f x := by
    rw [← sum_union (disjoint_sdiff_inter X Y), sdiff_union_inter]
  have hY : (∑ x ∈ Y \ X, f x) + ∑ x ∈ X ∩ Y, f x = ∑ x ∈ Y, f x := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter Y X), sdiff_union_inter]
  rw [hsymm, sum_union hXY]
  omega

/-- Two parallel matchings and an edge set give base matchings and a base edge set.
The base union stays connected, and its total cost does not increase. -/
theorem project_coupled {V E K : Type} [DecidableEq E] [DecidableEq K]
    (d : E → V × V) (w : E → ℕ)
    (A B S : Finset (E × K))
    (ha : ∀ v, ∃! e, e ∈ A ∧ ((d e.1).1 = v ∨ (d e.1).2 = v))
    (hb : ∀ v, ∃! e, e ∈ B ∧ ((d e.1).1 = v ∨ (d e.1).2 = v))
    (hc : Connected (fun e : E × K => d e.1) (symmDiff A B ∪ S)) :
    ∃ A' B' S' : Finset E,
      (∀ v, ∃! e, e ∈ A' ∧ ((d e).1 = v ∨ (d e).2 = v)) ∧
      (∀ v, ∃! e, e ∈ B' ∧ ((d e).1 = v ∨ (d e).2 = v)) ∧
      Connected d (symmDiff A' B' ∪ S') ∧
      (∑ e ∈ symmDiff A' B', w e) + 2 * ∑ e ∈ S', w e ≤
        (∑ e ∈ symmDiff A B, w e.1) + 2 * ∑ e ∈ S, w e.1 := by
  let A' : Finset E := A.image Prod.fst
  let B' : Finset E := B.image Prod.fst
  let T : Finset (E × K) := symmDiff A B
  let D : Finset E := T.image Prod.fst ∩ (A' ∩ B')
  let S' : Finset E := S.image Prod.fst ∪ D
  let C : Finset E := (A ∩ B).image Prod.fst
  refine ⟨A', B', S', image_matching d A ha, image_matching d B hb, ?_, ?_⟩
  · intro f hf
    apply hc f
    intro p hp
    apply hf
    rcases mem_union.mp hp with hpT | hpS
    · by_cases hAB' : p.1 ∈ A' ∩ B'
      · exact mem_union_right _ (mem_union_right _
          (mem_inter.mpr ⟨mem_image_of_mem Prod.fst hpT, hAB'⟩))
      · apply mem_union_left
        rw [Finset.mem_symmDiff] at hpT ⊢
        rcases hpT with ⟨hpA, -⟩ | ⟨hpB, -⟩
        · exact Or.inl ⟨mem_image_of_mem Prod.fst hpA, fun hpB' =>
            hAB' (mem_inter.mpr ⟨mem_image_of_mem Prod.fst hpA, hpB'⟩)⟩
        · exact Or.inr ⟨mem_image_of_mem Prod.fst hpB, fun hpA' =>
            hAB' (mem_inter.mpr ⟨hpA', mem_image_of_mem Prod.fst hpB⟩)⟩
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem Prod.fst hpS))
  · have hA_inj : Set.InjOn Prod.fst (A : Set (E × K)) := fst_injOn_matching d A ha
    have hB_inj : Set.InjOn Prod.fst (B : Set (E × K)) := fst_injOn_matching d B hb
    have hAB_inj : Set.InjOn Prod.fst ((A ∩ B : Finset (E × K)) : Set (E × K)) :=
      fun x hx y hy hxy => hA_inj (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
    have hC_sub : C ⊆ A' ∩ B' := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      exact mem_inter.mpr ⟨mem_image_of_mem Prod.fst (mem_inter.mp hp).1,
        mem_image_of_mem Prod.fst (mem_inter.mp hp).2⟩
    have hCD_disj : Disjoint C D := by
      rw [disjoint_left]
      intro e heC heD
      obtain ⟨q, hq, rfl⟩ := mem_image.mp heC
      obtain ⟨p, hpT, hpq⟩ := mem_image.mp (mem_inter.mp heD).1
      rcases Finset.mem_symmDiff.mp hpT with ⟨hpA, hpB⟩ | ⟨hpB, hpA⟩
      · have hpeq : p = q := hA_inj hpA (mem_inter.mp hq).1 hpq
        exact hpB (hpeq ▸ (mem_inter.mp hq).2)
      · have hpeq : p = q := hB_inj hpB (mem_inter.mp hq).2 hpq
        exact hpA (hpeq ▸ (mem_inter.mp hq).1)
    have hCD_le : (∑ e ∈ C, w e) + ∑ e ∈ D, w e ≤ ∑ e ∈ A' ∩ B', w e := by
      rw [← sum_union hCD_disj]
      exact sum_le_sum_of_subset (union_subset hC_sub inter_subset_right)
    have hsumA' : ∑ e ∈ A', w e = ∑ p ∈ A, w p.1 := sum_image hA_inj
    have hsumB' : ∑ e ∈ B', w e = ∑ p ∈ B, w p.1 := sum_image hB_inj
    have hsumC : ∑ e ∈ C, w e = ∑ p ∈ A ∩ B, w p.1 := sum_image hAB_inj
    have hident' := sum_symmDiff_add_two_inter A' B' w
    have hident := sum_symmDiff_add_two_inter A B (fun p => w p.1)
    have hS'_union : (∑ e ∈ S', w e) + ∑ e ∈ S.image Prod.fst ∩ D, w e =
        (∑ e ∈ S.image Prod.fst, w e) + ∑ e ∈ D, w e := sum_union_inter
    have hS_img : ∑ e ∈ S.image Prod.fst, w e ≤ ∑ p ∈ S, w p.1 :=
      sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    omega

#print axioms project_coupled

end RailBridge
