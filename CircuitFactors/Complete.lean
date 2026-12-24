import CircuitFactors.PartitionColors
import CircuitFactors.Interiors
import CircuitFactors.Prepare

/-!
# Complete disjoint regions with the free vertices
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset V)}

open scoped symmDiff

/-- Complete the partition with a singleton at each remaining vertex. -/
private theorem complete_regions (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (hn : ∀ A ∈ P, A.Nonempty) :
    ∃ C : Finpartition (univ : Finset V), ∀ A,
      A ∈ C.parts ↔ A ∈ P ∨ ∃ v, (∀ B ∈ P, v ∉ B) ∧ A = {v} := by
  let S := univ.filter fun A => A ∈ P ∨ ∃ v, (∀ B ∈ P, v ∉ B) ∧ A = {v}
  have h (A : Finset V) :
      A ∈ S ↔ A ∈ P ∨ ∃ v, (∀ B ∈ P, v ∉ B) ∧ A = {v} := by simp [S]
  have hall (v : V) (_ : v ∈ (univ : Finset V)) : ∃! A ∈ S, v ∈ A := by
    by_cases hv : ∃ A ∈ P, v ∈ A
    · obtain ⟨A,hA,hv⟩ := hv
      refine ⟨A,⟨(h A).mpr (.inl hA),hv⟩,?_⟩
      rintro B ⟨hB,hBv⟩
      rcases (h B).mp hB with hB|⟨z,hz,rfl⟩
      · by_contra hne
        exact disjoint_left.mp (hd hB hA hne) hBv hv
      · have hzv := mem_singleton.mp hBv
        exact (hz A hA (hzv ▸ hv)).elim
    push_neg at hv
    refine ⟨{v},⟨(h _).mpr (.inr ⟨v,hv,rfl⟩),mem_singleton_self v⟩,?_⟩
    rintro B ⟨hB,hBv⟩
    rcases (h B).mp hB with hB|⟨z,_,rfl⟩
    · exact (hv B hB hBv).elim
    rw [mem_singleton.mp hBv]
  have hne : ∅ ∉ S := by
    intro he
    rcases (h _).mp he with he|⟨z,_,h'⟩
    · exact not_nonempty_empty (hn _ he)
    exact not_nonempty_empty (h'.symm ▸ singleton_nonempty z)
  exact ⟨Finpartition.ofExistsUnique S (fun _ _ => subset_univ _) hall hne,h⟩

private theorem exterior_disjoint (C : Finpartition (univ : Finset V))
    {Y : Finset E} (hy : Y ⊆ C.parts.biUnion (border g)) {A : Finset V} (ha : A ∈ C.parts) :
    Disjoint Y (inside g A) := by
  refine disjoint_left.mpr fun e he hei => ?_
  obtain ⟨B,hb,hbe⟩ := mem_biUnion.mp (hy he)
  obtain ⟨h₁,h₂⟩ := mem_inside.mp hei
  apply mem_border.mp hbe
  exact ⟨fun h => by rwa [C.eq_of_mem_parts hb ha h h₁],
    fun h => by rwa [C.eq_of_mem_parts hb ha h h₂]⟩

private theorem prepare_part (hl : ∀ e, (g e).1 ≠ (g e).2) {X : Finset E}
    {M : V → Finset E} (hm : ∀ v, M v ⊆ star g v ∧ 2 * (X ∩ M v).card = (M v).card)
    (ha : ∀ A ∈ P, 4 ≤ A.card ∧ (border g A).card = 6 ∧
      ∀ v ∈ A, ∃ F : Finset E, Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A)
    {A : Finset V} (hA : A ∈ P ∨ ∃ v, A = {v}) :
    ∃ L ⊆ border g A, Even L.card ∧ ∀ Y : Finset E,
      Disjoint Y (inside g A) → Even (Y ∩ border g A).card → Even ((X ∆ Y) ∩ L).card →
      (4 ≤ L.card → (Y ∩ L).Nonempty ∧ (L \ Y).Nonempty) →
      ∃ D R : Finset E, R ⊆ inside g A ∧
        (A ∈ P → (D ∩ border g A).card = 2 ∧ Even (D ∩ inside g A).card) ∧
        (∀ v, A = {v} → D = M v) ∧
        ∀ v ∈ A, Even (D ∩ star g v).card ∧ Even ((Y ∪ R) ∩ star g v).card ∧
          ((Y ∪ R) ∩ (D ∩ star g v)).card % 2 = ((D ∩ star g v).card / 2) % 2 := by
  rcases hA with hA|⟨v,rfl⟩
  · obtain ⟨h₁,h₂,h₃⟩ := ha A hA
    obtain ⟨L,hL,he,hc,ht⟩ := prepare_shore hl h₁ h₂ h₃
    refine ⟨L,hL,he,?_⟩
    intro Y hy hy' _ hs
    obtain ⟨D,R,hr,hb,hi,h⟩ := ht Y hy hy' (hs hc).1 (hs hc).2
    refine ⟨D,R,hr,fun _ => ⟨hb,hi⟩,?_,h⟩
    rintro v rfl
    simp at h₁
  have hstar : border g {v} = star g v := by ext; simp [star,border]
  have hs := (hm v).1
  have hc := (hm v).2
  have he : Even (M v).card := ⟨(X ∩ M v).card, by omega⟩
  refine ⟨M v,hstar.symm ▸ hs,he,?_⟩
  intro Y _ hy hd _
  refine ⟨M v,∅,empty_subset _,?_,?_,?_⟩
  · intro h
    have := (ha _ h).1
    simp at this
  · intro w h
    rw [singleton_inj.mp h]
  · intro w hw
    rw [mem_singleton.mp hw,inter_eq_left.mpr hs,union_empty]
    rw [hstar] at hy
    exact ⟨he,hy,by rw [delta_parity hd]; omega⟩

/-- Keep the specified splits at free vertices while each factor crosses each chosen shore. -/
theorem split_two_trees (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (ha : ∀ A ∈ P, 4 ≤ A.card ∧ (border g A).card = 6 ∧
      ∀ v ∈ A, ∃ F : Finset E, Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A)
    {X : Finset E} (hx : EvenState g X)
    (M : V → Finset E) (hm : ∀ v, M v ⊆ star g v ∧ 2 * (X ∩ M v).card = (M v).card) :
    ∃ Z : Finset E, (∀ v, (Z ∩ star g v).card = 2) ∧
      (∀ A ∈ P, (Z ∩ border g A).Nonempty ∧ ((univ \ Z) ∩ border g A).Nonempty) ∧
      ∀ v, (∀ A ∈ P, v ∉ A) → 2 * (Z ∩ M v).card = (M v).card := by
  obtain ⟨C,hC⟩ := complete_regions hd fun A hA =>
    card_pos.mp (lt_of_lt_of_le (by decide) (ha _ hA).1)
  have hA (A) (h : A ∈ C.parts) : A ∈ P ∨ ∃ v, A = {v} := by
    rcases (hC A).mp h with h|⟨v,_,h⟩
    · exact .inl h
    exact .inr ⟨v,h⟩
  choose! L hs he hchoose using fun A h => prepare_part hl hm ha (hA A h)
  obtain ⟨Y,hy,hp⟩ := partition_colors (g := g) C L X (fun A h =>
    ⟨hs A h,he A h,even_border (quartic_even hg) _,even_inter_border hx _⟩)
  choose! D R hr haD hvD hh using fun A h =>
    hchoose A h Y (exterior_disjoint C hy h) (hp A h).1 (hp A h).2.1 (hp A h).2.2
  obtain ⟨Z,hz,hhalf⟩ := interior_halves C hl D R Y hr hh hg
  refine ⟨Z,hz,?_,?_⟩
  · intro A h
    have hc := (hC A).mpr (.inl h)
    obtain ⟨hpair,hi⟩ := haD A hc h
    have hred := one_red_port hl hpair hi (hhalf A hc)
    have hblue := card_sdiff_add_card_inter (D A ∩ border g A) Z
    rw [inter_comm _ Z,hred,hpair] at hblue
    obtain ⟨e,he'⟩ := card_pos.mp (show 0 < (Z ∩ (D A ∩ border g A)).card by omega)
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < ((D A ∩ border g A) \ Z).card by omega)
    exact ⟨⟨e,mem_inter.mpr ⟨(mem_inter.mp he').1,(mem_inter.mp (mem_inter.mp he').2).2⟩⟩,
      ⟨f,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hf).2⟩,
        (mem_inter.mp (mem_sdiff.mp hf).1).2⟩⟩⟩
  · intro v hv
    have hc := (hC {v}).mpr (.inr ⟨v,hv,rfl⟩)
    have h := hhalf _ hc v (mem_singleton_self v)
    rwa [hvD _ hc v rfl,inter_eq_left.mpr (hm v).1] at h

#print axioms split_two_trees

end
end RailBridge.Paired
