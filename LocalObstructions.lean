import FindDefect

namespace TourDecomposition.LocalObstructions
open Finset
open TourDecomposition.FindDefect

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- All nonempty vertex sets with a maximum of five elements. -/
def smallSets : Finset (Finset V) :=
  (Icc 1 5).disjiUnion (fun i => powersetCard i (univ : Finset V)) (by
    intro i _ j _ hij
    exact disjoint_left.mpr fun s hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2))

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

omit [LinearOrder V] in
theorem mem_smallSets (A : Finset V) :
    A ∈ smallSets (V := V) ↔ A.Nonempty ∧ A.card ≤ 5 := by
  rw [smallSets,mem_disjiUnion]
  constructor
  · rintro ⟨i,hi,hA⟩
    have h := mem_Icc.mp hi
    rw [← (mem_powersetCard.mp hA).2] at h
    exact ⟨card_pos.mp h.1,h.2⟩
  · rintro ⟨hne,hcard⟩
    exact ⟨A.card,mem_Icc.mpr ⟨card_pos.mpr hne,hcard⟩,
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

omit [LinearOrder V] in
theorem smallSets_card :
    (smallSets (V := V)).card = ∑ i ∈ Icc 1 5, (Fintype.card V).choose i := by
  simp only [smallSets,card_disjiUnion,card_powersetCard,card_univ]

theorem smallSets_card_le :
    (smallSets (V := V)).card ≤ Fintype.card V ^ 5 := by
  have hsub : smallSets (V := V) ⊆
      (univ : Finset (Fin 5 → V)).image (fun f => univ.image f) := by
    intro A hA
    obtain ⟨hne,hcard⟩ := (mem_smallSets _).mp hA
    obtain ⟨f,hf⟩ := exists_map_range hne hcard
    exact mem_image.mpr ⟨f,mem_univ _,hf⟩
  calc
    (smallSets (V := V)).card ≤ (univ : Finset (Fin 5 → V)).card :=
      (card_le_card hsub).trans card_image_le
    _ = Fintype.card V ^ 5 := by simp [Fintype.card_fun]

/-- Keep each small set that does not satisfy the local predicate. -/
def badSets (good : Finset V → Prop) [DecidablePred good] : Finset (Finset V) :=
  (smallSets (V := V)).filter fun A => ¬ good A

omit [LinearOrder V] in
theorem mem_badSets {good : Finset V → Prop} [DecidablePred good] (A : Finset V) :
    A ∈ badSets good ↔ A.Nonempty ∧ A.card ≤ 5 ∧ ¬ good A := by
  rw [badSets,Finset.mem_filter,mem_smallSets]
  tauto

omit [LinearOrder V] in
theorem badSets_nonempty {good : Finset V → Prop} [DecidablePred good]
    {A : Finset V} (hA : A ∈ badSets good) : A.Nonempty :=
  (mem_badSets A).mp hA |>.1

omit [LinearOrder V] in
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

/-- The search starts at zero and uses the same obstructions for all budgets. -/
def minimumDeletion (good : Finset V → Prop) [DecidablePred good] : Finset V :=
  let F := badSets good
  ((List.range (Fintype.card V + 1)).findSome? fun k => search k F).getD univ

theorem minimumDeletion_congr {g h : Finset V → Prop} [DecidablePred g] [DecidablePred h]
    (he : ∀ A, g A ↔ h A) : minimumDeletion g = minimumDeletion h := by
  have hb : badSets g = badSets h := by
    ext A
    rw [mem_badSets,mem_badSets,he]
  unfold minimumDeletion
  rw [hb]

theorem minimumDeletion_spec (good : Finset V → Prop) [DecidablePred good]
    (hempty : good ∅)
    (hlocal : ∀ S, good S ↔ ∀ A ⊆ S, A.card ≤ 5 → good A) :
    good (minimumDeletion good)ᶜ ∧ ∀ D : Finset V, good Dᶜ → (minimumDeletion good).card ≤ D.card := by
  let n := Fintype.card V
  let f := findDeletion good
  have hsome : ((List.range (n + 1)).findSome? f).isSome = true := by
    apply List.findSome?_isSome_iff.mpr
    refine ⟨n,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
    apply (findDeletion_success_iff _ hempty hlocal n).mpr
    exact ⟨univ,le_of_eq card_univ,by rw [compl_univ]; exact hempty⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp hsome
  have heq : minimumDeletion good = D := by
    change ((List.range (n + 1)).findSome? f).getD univ = D
    rw [hD]
    rfl
  rw [heq]
  obtain ⟨xs,k,ys,he,hk,hnone⟩ := List.findSome?_eq_some_iff.mp hD
  obtain ⟨hsize,hgood⟩ := findDeletion_sound hempty hlocal hk
  refine ⟨hgood,?_⟩
  intro E hE
  apply hsize.trans
  by_contra! hlt
  have hmem : E.card ∈ List.range (n + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (card_le_univ E))
  have hp := List.pairwise_lt_range (n := n + 1)
  rw [he,List.mem_append,List.mem_cons] at hmem
  rw [he,List.pairwise_append,List.pairwise_cons] at hp
  have hxs : E.card ∈ xs := by
    rcases hmem with h|h|h
    · exact h
    · exact False.elim (hlt.ne h)
    · exact False.elim ((not_lt_of_ge hlt.le) (hp.2.1.1 _ h))
  have hyes : (f E.card).isSome = true :=
    (findDeletion_success_iff _ hempty hlocal E.card).mpr ⟨E,le_rfl,hE⟩
  rw [hnone _ hxs] at hyes
  contradiction

/-- The search first succeeds at the size of the selected deletion set. -/
theorem first_budget (good : Finset V → Prop) [DecidablePred good]
    (hempty : good ∅)
    (hlocal : ∀ S, good S ↔ ∀ A ⊆ S, A.card ≤ 5 → good A) :
    let k := (minimumDeletion good).card
    let f := findDeletion good
    ((List.range k).findSome? f = none) ∧ f k = some (minimumDeletion good) := by
  intro k f
  obtain ⟨hg,hmin⟩ := minimumDeletion_spec good hempty hlocal
  have hno : (List.range k).findSome? f = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro i hi
    cases he : f i with
    | none => rfl
    | some D =>
      have hs := findDeletion_sound hempty hlocal he
      exact False.elim (not_le_of_gt (List.mem_range.mp hi) ((hmin D hs.2).trans hs.1))
  have hyes : (f k).isSome = true :=
    (findDeletion_success_iff _ hempty hlocal _).mpr
      ⟨minimumDeletion good,le_rfl,hg⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp hyes
  refine ⟨hno,?_⟩
  have hk : k ≤ Fintype.card V := card_le_univ _
  have heq : (List.range (Fintype.card V + 1)).findSome? f = some D := by
    rw [show Fintype.card V + 1 = k + 1 + (Fintype.card V - k) by omega,
      List.range_add,List.range_succ,List.findSome?_append,List.findSome?_append,hno,
      Option.none_or,List.findSome?_cons,hD]
    rfl
  change f k = some (((List.range (Fintype.card V + 1)).findSome? f).getD univ)
  rw [heq,hD]
  rfl

private theorem nodeBound_five (k : ℕ) : 4 * nodeBound 5 k + 1 = 5^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nodeBound,pow_succ,← ih]; ring

/-- The node count includes all budgets through the first success. -/
theorem total_search_bound (good : Finset V → Prop) [DecidablePred good] (k : ℕ) :
    16 * (∑ i ∈ range (k + 1), searchNodes i (badSets good)) +
      4 * (k + 1) + 5 ≤ 5^(k+2) := by
  have he : 16 * (∑ i ∈ range (k + 1), nodeBound 5 i) + 4 * (k + 1) + 5 = 5^(k+2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [sum_range_succ,pow_succ,← ih]
      have hh := nodeBound_five (k+1)
      rw [show k + 1 + 1 = k + 2 from rfl,← ih] at hh
      omega
  rw [← he]
  have hsum := sum_le_sum (s := range (k+1)) (fun i _ =>
    findDeletion_searchNodes_le good i)
  omega

#print axioms minimumDeletion_spec
#print axioms minimumDeletion_congr
#print axioms first_budget
#print axioms total_search_bound

#print axioms mem_smallSets
#print axioms smallSets_card
#print axioms smallSets_card_le
#print axioms hits_badSets_iff
#print axioms findDeletion_sound
#print axioms findDeletion_success_iff
#print axioms findDeletion_searchNodes_le

end TourDecomposition.LocalObstructions
