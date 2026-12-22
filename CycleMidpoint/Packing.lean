import CycleMidpoint.Blocks

/-!
# Contact bounds for a maximum family of disjoint cycles
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}

/-- Keep only nonempty even sets. A maximum family covers the graph if all degrees are even. -/
structure Packing (g : E → V × V) (P : Finset (Finset E)) : Prop where
  ne : ∀ ⦃A⦄, A ∈ P → A.Nonempty
  even : ∀ ⦃A⦄, A ∈ P → EvenState g A
  separate : ∀ ⦃A⦄, A ∈ P → ∀ ⦃B⦄, B ∈ P → A ≠ B → Disjoint A B

structure Maximum (g : E → V × V) (P : Finset (Finset E)) : Prop extends Packing g P where
  bound : ∀ ⦃Q⦄, Packing g Q → Q.card ≤ P.card

section Packing
omit [Fintype V] [DecidableEq V] [Fintype E]

omit [DecidableEq E] in
theorem Packing.sub (h : Packing g P) (hQ : Q ⊆ P) : Packing g Q :=
  ⟨fun _ ha => h.ne (hQ ha), fun _ ha => h.even (hQ ha),
    fun _ ha _ hb => h.separate (hQ ha) (hQ hb)⟩

theorem Packing.extend (h : Packing g P) (hn : A.Nonempty) (he : EvenState g A)
    (hd : ∀ B ∈ P, Disjoint A B) :
    Packing g (insert A P) ∧ (insert A P).card = P.card + 1 := by
  have hnP : A ∉ P := fun ha => hn.ne_empty (disjoint_self.mp (hd _ ha))
  refine ⟨⟨?_, ?_, ?_⟩, card_insert_of_not_mem hnP⟩
  · intro B hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hn
    · exact h.ne hb
  · intro B hb
    rcases mem_insert.mp hb with rfl | hb
    · exact he
    · exact h.even hb
  · intro B hb C hc hbc
    rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hc with rfl | hc'
    · contradiction
    · exact hd _ hc'
    · exact (hd _ hb').symm
    · exact h.separate hb' hc' hbc

theorem Packing.split (h : Packing g P) (ha : A ∈ P) (hf : ¬ Circuit g A) :
    ∃ Q, Packing g Q ∧ Q.card = P.card + 1 := by
  have hex : ∃ B ⊆ A, B.Nonempty ∧ EvenState g B ∧ B ≠ A := by
    by_contra! he
    exact hf ⟨h.ne ha, h.even ha, he⟩
  obtain ⟨B, hba, hn, he, hne⟩ := hex
  have hr : (A \ B).Nonempty :=
    sdiff_nonempty.mpr (fun hab => hne (Subset.antisymm hba hab))
  have hd : ∀ C ∈ P.erase A, Disjoint A C :=
    fun _ hc => h.separate ha (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
  obtain ⟨hp, hc⟩ := (h.sub (erase_subset A P)).extend hn he
    (fun C hC => (hd C hC).mono_left hba)
  have hdiff : ∀ C ∈ insert B (P.erase A), Disjoint (A \ B) C := by
    intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact sdiff_disjoint
    · exact (hd C hC).mono_left sdiff_subset
  obtain ⟨hp', hc'⟩ := hp.extend hr (rest_even (h.even ha) he hba) hdiff
  refine ⟨_, hp', ?_⟩
  rw [hc', hc, card_erase_add_one ha]

theorem Maximum.circuit (h : Maximum g P) (ha : A ∈ P) : Circuit g A := by
  by_contra hf
  obtain ⟨_, ht, hc⟩ := h.toPacking.split ha hf
  have := h.bound ht
  omega

theorem Maximum.cover [Fintype E] (h : Maximum g P) (he : EvenState g univ) :
    P.biUnion id = univ := by
  have hu : EvenState g (P.biUnion id) := by
    intro f
    rw [sum_biUnion (show (↑P : Set (Finset E)).PairwiseDisjoint id from
      fun _ ha _ hb hab => h.separate ha hb hab)]
    exact sum_eq_zero fun A ha => h.even ha f
  by_contra hmiss
  have hn : (univ \ P.biUnion id).Nonempty :=
    sdiff_nonempty.mpr fun hx => hmiss (Subset.antisymm (subset_univ _) hx)
  obtain ⟨hp, hc⟩ := h.toPacking.extend hn (rest_even he hu (subset_univ _))
    (fun B hb => sdiff_disjoint.mono_right (subset_biUnion_of_mem id hb))
  have := h.bound hp
  omega

end Packing


omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Maximum.replace (h : Maximum g P) (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B)
    {X Y : Finset E} (hx : X.Nonempty) (hy : Y.Nonempty) (hex : EvenState g X)
    (hey : EvenState g Y) (hd : Disjoint X Y) (hs : X ∪ Y ⊆ A ∪ B) :
    let R := (P.erase A).erase B
    Maximum g (insert X (insert Y R)) ∧
      ∀ f : Finset E → ℕ, (∑ Z ∈ insert X (insert Y R), f Z) + (f A + f B) =
        (∑ Z ∈ P, f Z) + (f X + f Y) := by
  let R := (P.erase A).erase B
  have hb' := mem_erase.mpr ⟨hne.symm, hb⟩
  have hr := h.toPacking.sub ((erase_subset B (P.erase A)).trans (erase_subset A P))
  have hs' : ∀ Z ∈ R, Disjoint (X ∪ Y) Z := by
    intro Z hz
    obtain ⟨hzb, hz'⟩ := mem_erase.mp hz
    obtain ⟨hza, hzP⟩ := mem_erase.mp hz'
    exact (disjoint_union_left.mpr ⟨h.separate ha hzP hza.symm,
      h.separate hb hzP hzb.symm⟩).mono_left hs
  obtain ⟨hY, hcY⟩ := hr.extend hy hey (fun Z hz => (hs' Z hz).mono_left subset_union_right)
  have hd' : ∀ Z ∈ insert Y R, Disjoint X Z := by
    intro Z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact hd
    · exact (hs' Z hz').mono_left subset_union_left
  obtain ⟨hX, hcX⟩ := hY.extend hx hex hd'
  refine ⟨⟨hX, fun Q hQ => (h.bound hQ).trans ?_⟩, ?_⟩
  · rw [hcX, hcY, card_erase_add_one hb', card_erase_add_one ha]
  · intro f
    have hxR : X ∉ insert Y R := fun hX => hx.ne_empty (disjoint_self.mp (hd' X hX))
    have hyR : Y ∉ R := fun hY => hy.ne_empty (disjoint_self.mp
      ((hs' Y hY).mono_left subset_union_right))
    rw [sum_insert hxR, sum_insert hyR]
    have h₁ := add_sum_erase _ f ha
    have h₂ := add_sum_erase _ f hb'
    unfold R
    omega

theorem Maximum.contacts_le_two (h : Maximum g P) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B) :
    (vertices g A ∩ vertices g B).card ≤ 2 := by
  by_contra! hk
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (vertices g A ∩ vertices g B).card by omega)
  obtain ⟨hva, hvb⟩ := mem_inter.mp hv
  have hd := h.separate ha hb hne
  have hs : ((A ∪ B) ∩ star g v).card = 4 := by
    rw [union_inter_distrib_right, card_union_of_disjoint
      ((hd.mono_left inter_subset_left).mono_right inter_subset_left),
      (h.circuit ha).degree hl hva, (h.circuit hb).degree hl hvb]
  let D := (A ∪ B) \ star g v
  have hsub : vertices g D ⊆ (vertices g A ∪ vertices g B).erase v := by
    intro w hw
    have h₁ := vertices_mono (g := g) (sdiff_subset : D ⊆ A ∪ B) hw
    rw [vertices_union] at h₁
    refine mem_erase.mpr ⟨?_, h₁⟩
    rintro rfl
    obtain ⟨e, he⟩ := (vertex_iff hl).mp hw
    exact (mem_sdiff.mp (mem_inter.mp he).1).2 (mem_inter.mp he).2
  have hlower : (vertices g D).card ≤ D.card ∧ 0 < D.card := by
    have hvu := card_le_card hsub
    rw [card_erase_of_mem (mem_union_left _ hva)] at hvu
    have hab := card_sdiff_add_card_inter (A ∪ B) (star g v)
    rw [hs, card_union_of_disjoint hd] at hab
    have hsum := card_union_add_card_inter (vertices g A) (vertices g B)
    have hmin := card_le_card (inter_subset_left (s₁ := vertices g A) (s₂ := vertices g B))
    have hmin' := card_le_card (inter_subset_right (s₁ := vertices g A) (s₂ := vertices g B))
    have ca := (h.circuit ha).card hl
    have cb := (h.circuit hb).card hl
    unfold D at *
    omega
  obtain ⟨X, hX, hx, hex⟩ := exists_even_subset (g := g) (card_pos.mp hlower.2) hlower.1
  let Y := (A ∪ B) \ X
  have hxa : X ⊆ A ∪ B := hX.trans sdiff_subset
  have hy : Y ∩ star g v = (A ∪ B) ∩ star g v := by
    ext e
    simp only [Y, mem_inter, mem_sdiff]
    exact ⟨fun he => ⟨he.1.1, he.2⟩, fun he =>
      ⟨⟨he.1, fun hx' => (mem_sdiff.mp (hX hx')).2 he.2⟩, he.2⟩⟩
  have hvY : v ∈ vertices g Y := (vertex_iff hl).mpr (card_pos.mp (by rw [hy, hs]; decide))
  have hnY := ((vertex_iff hl).mp hvY).mono inter_subset_left
  have h' := (h.replace ha hb hne hx hnY hex
    (rest_even (union_even (h.even ha) (h.even hb) hd) hex hxa)
    disjoint_sdiff (union_subset hxa sdiff_subset)).1
  have hdeg := (h'.circuit (mem_insert_of_mem (mem_insert_self Y _))).degree hl hvY
  rw [hy, hs] at hdeg
  contradiction

end CycleMidpoint
