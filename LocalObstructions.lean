import FindDefect

namespace TourDecomposition.LocalObstructions
open Finset
open TourDecomposition.FindDefect

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- All nonempty vertex sets with a maximum of five elements. -/
def smallSets : Finset (Finset V) :=
  (univ : Finset (Fin 5 → V)).image fun f => univ.image f

omit [Fintype V] in
private theorem exists_map_range {A : Finset V} (hne : A.Nonempty)
    (hcard : A.card ≤ 5) : ∃ f : Fin 5 → V, univ.image f = A := by
  obtain ⟨a,ha⟩ := hne
  let f : Fin 5 → V := fun i =>
    if h : i.val < A.card then (A.equivFin.symm ⟨i.val,h⟩).val else a
  refine ⟨f,Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    unfold f
    split
    · exact (A.equivFin.symm _).property
    · exact ha
  · intro x hx
    let j : Fin A.card := A.equivFin ⟨x,hx⟩
    let i : Fin 5 := Fin.castLE hcard j
    have hi : i.val < A.card := j.isLt
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    change (if h : i.val < A.card then (A.equivFin.symm ⟨i.val,h⟩).val else a) = x
    rw [dif_pos hi]
    have hij : (⟨i.val,hi⟩ : Fin A.card) = j := Fin.ext rfl
    rw [hij]
    exact congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨x,hx⟩)

theorem mem_smallSets (A : Finset V) :
    A ∈ smallSets (V := V) ↔ A.Nonempty ∧ A.card ≤ 5 := by
  constructor
  · intro hA
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hA
    constructor
    · exact ⟨f 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
    · exact (Finset.card_image_le).trans (by simp)
  · rintro ⟨hne,hcard⟩
    obtain ⟨f,hf⟩ := exists_map_range hne hcard
    apply Finset.mem_image.mpr
    exact ⟨f,Finset.mem_univ _,hf⟩

theorem smallSets_card_le :
    (smallSets (V := V)).card ≤ Fintype.card V ^ 5 := by
  calc
    (smallSets (V := V)).card ≤ (univ : Finset (Fin 5 → V)).card :=
      Finset.card_image_le
    _ = Fintype.card V ^ 5 := by simp [Fintype.card_fun]

/-- Keep each small set that does not satisfy the local predicate. -/
def badSets (good : Finset V → Prop) [DecidablePred good] : Finset (Finset V) :=
  (smallSets (V := V)).filter fun A => ¬ good A

theorem mem_badSets {good : Finset V → Prop} [DecidablePred good] (A : Finset V) :
    A ∈ badSets good ↔ A.Nonempty ∧ A.card ≤ 5 ∧ ¬ good A := by
  rw [badSets,Finset.mem_filter,mem_smallSets]
  tauto

theorem badSets_nonempty {good : Finset V → Prop} [DecidablePred good]
    {A : Finset V} (hA : A ∈ badSets good) : A.Nonempty :=
  (mem_badSets A).mp hA |>.1

theorem badSets_card_le_five {good : Finset V → Prop} [DecidablePred good]
    {A : Finset V} (hA : A ∈ badSets good) : A.card ≤ 5 :=
  (mem_badSets A).mp hA |>.2.1

/-- Find a set of at most `k` vertices that intersects each bad set. -/
def findDeletion (good : Finset V → Prop) [DecidablePred good] (k : ℕ) :
    Option (Finset V) :=
  search k (badSets good)

theorem hits_badSets_iff {good : Finset V → Prop} [DecidablePred good]
    (hempty : good ∅)
    (hlocal : ∀ S, good S ↔ ∀ A ⊆ S, A.card ≤ 5 → good A)
    (D : Finset V) : Hits D (badSets good) ↔ good Dᶜ := by
  constructor
  · intro hhit
    apply (hlocal Dᶜ).mpr
    intro A hsub hcard
    by_cases hAe : A = ∅
    · simpa [hAe] using hempty
    · by_contra hbad
      have hA : A ∈ badSets good := (mem_badSets A).mpr
        ⟨Finset.nonempty_iff_ne_empty.mpr hAe,hcard,hbad⟩
      obtain ⟨v,hvA,hvD⟩ := hhit A hA
      exact (Finset.mem_compl.mp (hsub hvA)) hvD
  · intro hgood A hA
    have hdata := (mem_badSets A).mp hA
    by_contra hmiss
    push_neg at hmiss
    have hsub : A ⊆ Dᶜ := fun x hx => Finset.mem_compl.mpr (hmiss x hx)
    have hsmall := (hlocal Dᶜ).mp hgood A hsub hdata.2.1
    exact hdata.2.2 hsmall

theorem findDeletion_sound {good : Finset V → Prop} [DecidablePred good]
    (hempty : good ∅)
    (hlocal : ∀ S, good S ↔ ∀ A ⊆ S, A.card ≤ 5 → good A)
    {k : ℕ} {D : Finset V} (h : findDeletion good k = some D) :
    D.card ≤ k ∧ good Dᶜ := by
  have hs := search_sound h
  exact ⟨hs.1,(hits_badSets_iff hempty hlocal D).mp hs.2⟩

theorem findDeletion_success_iff (good : Finset V → Prop) [DecidablePred good]
    (hempty : good ∅)
    (hlocal : ∀ S, good S ↔ ∀ A ⊆ S, A.card ≤ 5 → good A)
    (k : ℕ) :
    (findDeletion good k).isSome = true ↔
      ∃ D : Finset V, D.card ≤ k ∧ good Dᶜ := by
  rw [findDeletion,search_success_iff (fun A hA => badSets_nonempty hA)]
  exact exists_congr fun D => and_congr_right fun _ => hits_badSets_iff hempty hlocal D

theorem findDeletion_searchNodes_le (good : Finset V → Prop) [DecidablePred good]
    (k : ℕ) : searchNodes k (badSets good) ≤ nodeBound 5 k :=
  searchNodes_le fun _ hA => badSets_card_le_five hA

#print axioms mem_smallSets
#print axioms smallSets_card_le
#print axioms hits_badSets_iff
#print axioms findDeletion_sound
#print axioms findDeletion_success_iff
#print axioms findDeletion_searchNodes_le

end TourDecomposition.LocalObstructions
