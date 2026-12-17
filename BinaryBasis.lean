import BoundaryRank

open scoped BigOperators

namespace BinaryBasis

section Elimination

variable {α B : Type*}

/-- A pivot with its input label, coordinate and residual row. -/
structure Pivot (α B : Type*) where
  label : α
  coord : B
  residual : B → ZMod 2

/-- Use the preceding pivots to eliminate coordinates of a binary row. -/
def reduceRow (basis : List (Pivot α B)) (r : B → ZMod 2) : B → ZMod 2 :=
  basis.foldl (fun cur p => if cur p.coord = 0 then cur else cur + p.residual) r

/-- Find the first coordinate in `coords` where `r` is not zero. -/
def firstNonzeroCoord (coords : List B) (r : B → ZMod 2) : Option B :=
  coords.find? (fun b => decide (r b ≠ 0))

/-- Eliminate the pivot coordinates of row `a`. Add a pivot for a nonzero residual. -/
def insertLabel (coords : List B) (row : α → B → ZMod 2)
    (basis : List (Pivot α B)) (a : α) : List (Pivot α B) :=
  let r := reduceRow basis (row a)
  match firstNonzeroCoord coords r with
  | none => basis
  | some b => basis ++ [⟨a, b, r⟩]

/-- Select triangular pivots from a list of labels in input order. -/
def selectPivots (coords : List B) (row : α → B → ZMod 2) (xs : List α) :
    List (Pivot α B) :=
  xs.foldl (insertLabel coords row) []

/-- The selected pivot labels stay in input order. -/
def selectLabels (coords : List B) (row : α → B → ZMod 2) (xs : List α) : List α :=
  (selectPivots coords row xs).map Pivot.label

/-- A pivot list is triangular if each pivot is `1` on its coordinate and `0` on previous pivot coordinates. -/
def IsTriangular (basis : List (Pivot α B)) : Prop :=
  (∀ p ∈ basis, p.residual p.coord = 1) ∧
    basis.Pairwise (fun p₁ p₂ => p₂.residual p₁.coord = 0)

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma reduceRow_apply_of_forall_zero (basis : List (Pivot α B)) (r : B → ZMod 2) (b : B)
    (hzero : ∀ p ∈ basis, p.residual b = 0) :
    reduceRow basis r b = r b := by
  induction basis generalizing r with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.residual b = 0 := hzero p (List.mem_cons_self)
    have hps : ∀ q ∈ ps, q.residual b = 0 := fun q hq => hzero q (List.mem_cons_of_mem p hq)
    change reduceRow ps (if r p.coord = 0 then r else r + p.residual) b = r b
    rw [ih _ hps]
    split_ifs
    · rfl
    · simp [Pi.add_apply, hp]

/-- The function `reduceRow` sets each pivot coordinate of a triangular basis to zero. -/
theorem reduceRow_pivot_eq_zero {basis : List (Pivot α B)} (htri : IsTriangular basis)
    (r : B → ZMod 2) :
    ∀ p ∈ basis, reduceRow basis r p.coord = 0 := by
  induction basis generalizing r with
  | nil =>
    intro p hp
    cases hp
  | cons p ps ih =>
    rcases htri with ⟨hone, hpair⟩
    rcases List.pairwise_cons.mp hpair with ⟨hpzero, hpspair⟩
    have hp1 : p.residual p.coord = 1 := hone p List.mem_cons_self
    have htri_ps : IsTriangular ps :=
      ⟨fun q hq => hone q (List.mem_cons_of_mem p hq), hpspair⟩
    let r' : B → ZMod 2 := if r p.coord = 0 then r else r + p.residual
    have hr'p : r' p.coord = 0 := by
      dsimp only [r']
      split_ifs with h0
      · exact h0
      · have h1 : r p.coord = 1 := zmod2_eq_one_of_ne_zero h0
        simp [Pi.add_apply, h1, hp1]
        rfl
    intro q hq
    change reduceRow ps r' q.coord = 0
    rcases List.mem_cons.mp hq with hqp | hqps
    · rw [hqp, reduceRow_apply_of_forall_zero ps r' p.coord hpzero, hr'p]
    · exact ih htri_ps r' q hqps

private lemma isTriangular_insertLabel (coords : List B) (row : α → B → ZMod 2)
    {basis : List (Pivot α B)} (htri : IsTriangular basis) (a : α) :
    IsTriangular (insertLabel coords row basis a) := by
  unfold insertLabel
  dsimp only
  cases hfind : firstNonzeroCoord coords (reduceRow basis (row a)) with
  | none => exact htri
  | some b =>
    have hbne : reduceRow basis (row a) b ≠ 0 := by
      have hpred := List.find?_some hfind
      simpa using hpred
    have hb1 : reduceRow basis (row a) b = 1 := zmod2_eq_one_of_ne_zero hbne
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact htri.1 p hp
      · rcases List.mem_singleton.mp hp with rfl
        exact hb1
    · rw [List.pairwise_append]
      refine ⟨htri.2, List.pairwise_singleton _ _, ?_⟩
      intro p₁ hp₁ p₂ hp₂
      rcases List.mem_singleton.mp hp₂ with rfl
      exact reduceRow_pivot_eq_zero htri (row a) p₁ hp₁

private lemma isTriangular_foldl_insertLabel (coords : List B) (row : α → B → ZMod 2)
    (xs : List α) {basis : List (Pivot α B)} (htri : IsTriangular basis) :
    IsTriangular (xs.foldl (insertLabel coords row) basis) := by
  induction xs generalizing basis with
  | nil => exact htri
  | cons a rest ih =>
    exact ih (isTriangular_insertLabel coords row htri a)

/-- The pivot list from `selectPivots` is triangular. -/
theorem selectPivots_isTriangular (coords : List B) (row : α → B → ZMod 2) (xs : List α) :
    IsTriangular (selectPivots coords row xs) :=
  isTriangular_foldl_insertLabel coords row xs ⟨(fun _ h => by cases h), List.Pairwise.nil⟩

private lemma nodup_coords_of_isTriangular {basis : List (Pivot α B)} (htri : IsTriangular basis) :
    (basis.map Pivot.coord).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine htri.2.imp_of_mem ?_
  intro p₁ p₂ _ hp₂ hzero heq
  have h1 : p₂.residual p₂.coord = 1 := htri.1 p₂ hp₂
  rw [← heq, hzero] at h1
  exact zero_ne_one h1

private lemma map_label_foldl_sublist (coords : List B) (row : α → B → ZMod 2)
    (xs : List α) (basis : List (Pivot α B)) :
    ((xs.foldl (insertLabel coords row) basis).map Pivot.label).Sublist
      (basis.map Pivot.label ++ xs) := by
  induction xs generalizing basis with
  | nil =>
    simp
  | cons a rest ih =>
    have hstep := ih (insertLabel coords row basis a)
    refine hstep.trans ?_
    unfold insertLabel
    dsimp only
    cases firstNonzeroCoord coords (reduceRow basis (row a)) with
    | none =>
      exact List.Sublist.append_left (List.sublist_cons_self a rest) _
    | some b =>
      simp [List.append_assoc]

/-- The selected labels are a sublist of the input list. -/
theorem selectLabels_sublist (coords : List B) (row : α → B → ZMod 2) (xs : List α) :
    (selectLabels coords row xs).Sublist xs := by
  simpa [selectLabels, selectPivots] using map_label_foldl_sublist coords row xs []

/-- The selected labels keep the cost order of the input list. -/
theorem selectLabels_sorted {β : Type*} [Preorder β]
    (coords : List B) (row : α → B → ZMod 2) (cost : α → β) (xs : List α)
    (hsorted : xs.Pairwise (fun x y => cost x ≤ cost y)) :
    (selectLabels coords row xs).Pairwise (fun x y => cost x ≤ cost y) :=
  hsorted.sublist (selectLabels_sublist coords row xs)

/-- The number of selected labels is less than or equal to `Fintype.card B`. -/
theorem selectLabels_length_le_card [Fintype B] [DecidableEq B]
    (coords : List B) (row : α → B → ZMod 2) (xs : List α) :
    (selectLabels coords row xs).length ≤ Fintype.card B := by
  have hnodup : ((selectPivots coords row xs).map Pivot.coord).Nodup :=
    nodup_coords_of_isTriangular (selectPivots_isTriangular coords row xs)
  calc
    (selectLabels coords row xs).length
        = ((selectPivots coords row xs).map Pivot.coord).length := by
          simp [selectLabels]
    _ = ((selectPivots coords row xs).map Pivot.coord).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ Fintype.card B := Finset.card_le_univ _

private lemma isPrefix_insertLabel (coords : List B) (row : α → B → ZMod 2)
    (basis : List (Pivot α B)) (a : α) :
    basis <+: insertLabel coords row basis a := by
  unfold insertLabel
  dsimp only
  cases firstNonzeroCoord coords (reduceRow basis (row a)) with
  | none => exact List.prefix_refl basis
  | some b => exact List.prefix_append basis [⟨a, b, reduceRow basis (row a)⟩]

private lemma isPrefix_foldl_insertLabel (coords : List B) (row : α → B → ZMod 2)
    (xs : List α) (basis : List (Pivot α B)) :
    basis <+: xs.foldl (insertLabel coords row) basis := by
  induction xs generalizing basis with
  | nil => exact List.prefix_refl basis
  | cons a rest ih =>
    exact (isPrefix_insertLabel coords row basis a).trans
      (ih (insertLabel coords row basis a))

private lemma dotProduct_reduceRow_of_forall_zero [Fintype B]
    (basis : List (Pivot α B)) (r t : B → ZMod 2)
    (hzero : ∀ p ∈ basis, p.residual ⬝ᵥ t = 0) :
    reduceRow basis r ⬝ᵥ t = r ⬝ᵥ t := by
  induction basis generalizing r with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.residual ⬝ᵥ t = 0 := hzero p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.residual ⬝ᵥ t = 0 := fun q hq => hzero q (List.mem_cons_of_mem p hq)
    change reduceRow ps (if r p.coord = 0 then r else r + p.residual) ⬝ᵥ t = r ⬝ᵥ t
    rw [ih _ hps]
    split_ifs
    · rfl
    · rw [add_dotProduct, hp, add_zero]

private def PreservesOrthogonality [Fintype B] (row : α → B → ZMod 2)
    (basis : List (Pivot α B)) : Prop :=
  ∀ t : B → ZMod 2,
    (∀ p ∈ basis, row p.label ⬝ᵥ t = 0) → ∀ p ∈ basis, p.residual ⬝ᵥ t = 0

private lemma preservesOrthogonality_insertLabel [Fintype B]
    (coords : List B) (row : α → B → ZMod 2) {basis : List (Pivot α B)}
    (horth : PreservesOrthogonality row basis) (a : α) :
    PreservesOrthogonality row (insertLabel coords row basis a) := by
  unfold insertLabel
  dsimp only
  cases firstNonzeroCoord coords (reduceRow basis (row a)) with
  | none => exact horth
  | some b =>
    intro t ht p hp
    have ht_basis : ∀ q ∈ basis, row q.label ⬝ᵥ t = 0 :=
      fun q hq => ht q (List.mem_append_left _ hq)
    have hta : row a ⬝ᵥ t = 0 :=
      ht ⟨a, b, reduceRow basis (row a)⟩ (List.mem_append_right _ (List.mem_singleton_self _))
    have hres_basis : ∀ q ∈ basis, q.residual ⬝ᵥ t = 0 := horth t ht_basis
    rcases List.mem_append.mp hp with hp | hp
    · exact hres_basis p hp
    · rcases List.mem_singleton.mp hp with rfl
      rw [dotProduct_reduceRow_of_forall_zero basis (row a) t hres_basis, hta]

private lemma preservesOrthogonality_foldl_insertLabel [Fintype B]
    (coords : List B) (row : α → B → ZMod 2) (xs : List α) {basis : List (Pivot α B)}
    (horth : PreservesOrthogonality row basis) :
    PreservesOrthogonality row (xs.foldl (insertLabel coords row) basis) := by
  induction xs generalizing basis with
  | nil => exact horth
  | cons a rest ih =>
    exact ih (preservesOrthogonality_insertLabel coords row horth a)

private lemma exists_coord_ne_zero_of_dotProduct_ne_zero [Fintype B]
    {r t : B → ZMod 2} (h : r ⬝ᵥ t ≠ 0) :
    ∃ b : B, r b ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply h
  simp [dotProduct, hall]

/-- Each query that is not zero on an input row is not zero on a selected row of equal or less cost. -/
theorem selectLabels_representative
    {β : Type*} [Fintype B] [DecidableEq B] [Preorder β]
    (coords : List B) (hcoords : ∀ b : B, b ∈ coords)
    (row : α → B → ZMod 2) (cost : α → β) (xs : List α)
    (hsorted : xs.Pairwise (fun x y => cost x ≤ cost y))
    (a : α) (ha : a ∈ xs) (t : B → ZMod 2) (ht : row a ⬝ᵥ t ≠ 0) :
    ∃ a' ∈ selectLabels coords row xs, cost a' ≤ cost a ∧ row a' ⬝ᵥ t ≠ 0 := by
  obtain ⟨pref, suff, rfl⟩ := List.append_of_mem ha
  have hcost_pref : ∀ x ∈ pref, cost x ≤ cost a := by
    have hpair := (List.pairwise_append.mp hsorted).2.2
    intro x hx
    exact hpair x hx a List.mem_cons_self
  let basisPref : List (Pivot α B) := selectPivots coords row pref
  let basisAfter : List (Pivot α B) := insertLabel coords row basisPref a
  have hfinal : selectPivots coords row (pref ++ a :: suff) =
      suff.foldl (insertLabel coords row) basisAfter := by
    simp [selectPivots, basisPref, basisAfter, List.foldl_append]
  have hsub_after : ∀ p ∈ basisAfter, p ∈ selectPivots coords row (pref ++ a :: suff) := by
    intro p hp
    rw [hfinal]
    exact (isPrefix_foldl_insertLabel coords row suff basisAfter).subset hp
  have hcost_after : ∀ p ∈ basisAfter, cost p.label ≤ cost a := by
    intro p hp
    dsimp only [basisAfter, insertLabel] at hp
    cases hfind : firstNonzeroCoord coords (reduceRow basisPref (row a)) with
    | none =>
      rw [hfind] at hp
      have hlabel : p.label ∈ pref :=
        (selectLabels_sublist coords row pref).subset (List.mem_map_of_mem hp)
      exact hcost_pref p.label hlabel
    | some b =>
      rw [hfind] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have hlabel : p.label ∈ pref :=
          (selectLabels_sublist coords row pref).subset (List.mem_map_of_mem hp)
        exact hcost_pref p.label hlabel
      · rcases List.mem_singleton.mp hp with rfl
        exact le_refl (cost a)
  by_contra hnone
  push_neg at hnone
  have hall_after : ∀ p ∈ basisAfter, row p.label ⬝ᵥ t = 0 := by
    intro p hp
    exact hnone p.label (List.mem_map_of_mem (hsub_after p hp)) (hcost_after p hp)
  have hall_pref : ∀ p ∈ basisPref, row p.label ⬝ᵥ t = 0 :=
    fun p hp => hall_after p ((isPrefix_insertLabel coords row basisPref a).subset hp)
  have horth_pref : PreservesOrthogonality row basisPref :=
    preservesOrthogonality_foldl_insertLabel coords row pref (fun _ _ _ hp => by cases hp)
  have hres_pref : ∀ p ∈ basisPref, p.residual ⬝ᵥ t = 0 := horth_pref t hall_pref
  have hr_dot : reduceRow basisPref (row a) ⬝ᵥ t ≠ 0 := by
    rw [dotProduct_reduceRow_of_forall_zero basisPref (row a) t hres_pref]
    exact ht
  obtain ⟨b, hb⟩ := exists_coord_ne_zero_of_dotProduct_ne_zero hr_dot
  cases hfind : firstNonzeroCoord coords (reduceRow basisPref (row a)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind b (hcoords b)
    exact hb (by simpa using hfalse)
  | some b₀ =>
    have hmem : (⟨a, b₀, reduceRow basisPref (row a)⟩ : Pivot α B) ∈ basisAfter := by
      simp [basisAfter, insertLabel, hfind]
    exact ht (hall_after _ hmem)

end Elimination

section FintypeWrapper

variable {α B : Type*} [Fintype B]

/-- Select labels with `Finset.univ.toList` as the coordinate list. -/
noncomputable def selectLabelsUniv (row : α → B → ZMod 2) (xs : List α) : List α :=
  selectLabels (Finset.univ : Finset B).toList row xs

/-- The labels from `selectLabelsUniv` are a sublist of the input list. -/
theorem selectLabelsUniv_sublist (row : α → B → ZMod 2) (xs : List α) :
    (selectLabelsUniv row xs).Sublist xs :=
  selectLabels_sublist (Finset.univ : Finset B).toList row xs

/-- The number of labels from `selectLabelsUniv` is less than or equal to `Fintype.card B`. -/
theorem selectLabelsUniv_length_le_card [DecidableEq B] (row : α → B → ZMod 2) (xs : List α) :
    (selectLabelsUniv row xs).length ≤ Fintype.card B :=
  selectLabels_length_le_card (Finset.univ : Finset B).toList row xs

/-- Each query that is not zero on an input row is not zero on a label from `selectLabelsUniv` of equal or less cost. -/
theorem selectLabelsUniv_representative
    {β : Type*} [DecidableEq B] [Preorder β]
    (row : α → B → ZMod 2) (cost : α → β) (xs : List α)
    (hsorted : xs.Pairwise (fun x y => cost x ≤ cost y))
    (a : α) (ha : a ∈ xs) (t : B → ZMod 2) (ht : row a ⬝ᵥ t ≠ 0) :
    ∃ a' ∈ selectLabelsUniv row xs, cost a' ≤ cost a ∧ row a' ⬝ᵥ t ≠ 0 :=
  selectLabels_representative (Finset.univ : Finset B).toList
    (fun b => Finset.mem_toList.mpr (Finset.mem_univ b))
    row cost xs hsorted a ha t ht

end FintypeWrapper

section BoundaryRepresentative

variable {α B : Type*} [DecidableEq B]

/-- Calculate the rooted binary colorings with support in `verts` and value `0` at `b`. -/
def rootedColorings (b : B) : List B → List (BoundaryRank.RootedColoring B b)
  | [] => [⟨fun _ => 0, rfl⟩]
  | v :: vs =>
    let rest := rootedColorings b vs
    if hv : v = b then
      rest
    else
      rest ++ rest.map fun f =>
        ⟨fun x => if x = v then 1 else f.1 x, by simp [Ne.symm hv, f.2]⟩

private lemma mem_rootedColorings_of_support (b : B) (verts : List B) :
    ∀ f : BoundaryRank.RootedColoring B b,
      (∀ x : B, f.1 x ≠ 0 → x ∈ verts) → f ∈ rootedColorings b verts := by
  induction verts with
  | nil =>
    intro f hsupp
    have hzero : f = ⟨fun _ => 0, rfl⟩ := by
      ext x
      by_contra hx
      exact absurd (hsupp x hx) (by simp)
    rw [hzero]
    simp [rootedColorings]
  | cons v vs ih =>
    intro f hsupp
    simp only [rootedColorings]
    split_ifs with hv
    · refine ih f ?_
      intro x hx
      have hxv : x ≠ v := by
        intro h
        rw [h, hv] at hx
        exact hx f.2
      exact (List.mem_cons.mp (hsupp x hx)).resolve_left hxv
    · by_cases hfv : f.1 v = 0
      · refine List.mem_append_left _ (ih f ?_)
        intro x hx
        have hxv : x ≠ v := fun h => hx (h ▸ hfv)
        exact (List.mem_cons.mp (hsupp x hx)).resolve_left hxv
      · let f' : BoundaryRank.RootedColoring B b :=
          ⟨fun x => if x = v then 0 else f.1 x, by simp [Ne.symm hv, f.2]⟩
        have hf'_mem : f' ∈ rootedColorings b vs := by
          refine ih f' ?_
          intro x hx
          have hxv : x ≠ v := by
            intro h
            simp [f', h] at hx
          have hfx : f.1 x ≠ 0 := by simpa [f', hxv] using hx
          exact (List.mem_cons.mp (hsupp x hfx)).resolve_left hxv
        refine List.mem_append_right _ (List.mem_map.mpr ⟨f', hf'_mem, ?_⟩)
        ext x
        by_cases hxv : x = v
        · subst hxv
          simpa using (zmod2_eq_one_of_ne_zero hfv).symm
        · simp [f', hxv]

/-- Each rooted binary coloring is in `rootedColorings b verts` when `verts` contains all vertices. -/
theorem mem_rootedColorings (b : B) (verts : List B) (hverts : ∀ x : B, x ∈ verts)
    (f : BoundaryRank.RootedColoring B b) :
    f ∈ rootedColorings b verts :=
  mem_rootedColorings_of_support b verts f (fun x _ => hverts x)

/-- Select a weighted representative family of boundary graphs in cost order. -/
def selectBoundaryRepresentatives (verts : List B) (b : B)
    (G : α → Finset (B × B)) (xs : List α) : List α :=
  selectLabels (rootedColorings b verts) (fun a => BoundaryRank.indicator b (G a)) xs

/-- The selected boundary graphs are a sublist of the input list. -/
theorem selectBoundaryRepresentatives_sublist (verts : List B) (b : B)
    (G : α → Finset (B × B)) (xs : List α) :
    (selectBoundaryRepresentatives verts b G xs).Sublist xs :=
  selectLabels_sublist (rootedColorings b verts) (fun a => BoundaryRank.indicator b (G a)) xs

/-- The number of selected boundary graphs is less than or equal to `2 ^ (Fintype.card B - 1)`. -/
theorem selectBoundaryRepresentatives_length_le [Fintype B] (verts : List B) (b : B)
    (G : α → Finset (B × B)) (xs : List α) :
    (selectBoundaryRepresentatives verts b G xs).length ≤ 2 ^ (Fintype.card B - 1) := by
  simpa [BoundaryRank.card_rootedColoring b] using
    selectLabels_length_le_card (rootedColorings b verts)
      (fun a => BoundaryRank.indicator b (G a)) xs

/-- Each connected union with an input boundary graph is also connected with a selected graph of equal or less cost. -/
theorem selectBoundaryRepresentatives_connected
    {β : Type*} [Fintype B] [Preorder β]
    (verts : List B) (hverts : ∀ x : B, x ∈ verts) (b : B)
    (G : α → Finset (B × B)) (cost : α → β) (xs : List α)
    (hsorted : xs.Pairwise (fun x y => cost x ≤ cost y))
    (a : α) (ha : a ∈ xs) (H : Finset (B × B))
    (hconn : BoundaryRank.connected (G a ∪ H)) :
    ∃ a' ∈ selectBoundaryRepresentatives verts b G xs,
      cost a' ≤ cost a ∧ BoundaryRank.connected (G a' ∪ H) := by
  have hdot : BoundaryRank.indicator b (G a) ⬝ᵥ BoundaryRank.indicator b H ≠ 0 :=
    (BoundaryRank.dotProduct_indicator_ne_zero_iff b (G a) H).mpr hconn
  obtain ⟨a', ha', hle, hdot'⟩ :=
    selectLabels_representative (rootedColorings b verts)
      (mem_rootedColorings b verts hverts)
      (fun x => BoundaryRank.indicator b (G x)) cost xs hsorted a ha
      (BoundaryRank.indicator b H) hdot
  exact ⟨a', ha', hle, (BoundaryRank.dotProduct_indicator_ne_zero_iff b (G a') H).mp hdot'⟩

end BoundaryRepresentative

end BinaryBasis

#print axioms BinaryBasis.reduceRow_pivot_eq_zero
#print axioms BinaryBasis.selectPivots_isTriangular
#print axioms BinaryBasis.selectLabels_sublist
#print axioms BinaryBasis.selectLabels_sorted
#print axioms BinaryBasis.selectLabels_length_le_card
#print axioms BinaryBasis.selectLabels_representative
#print axioms BinaryBasis.selectLabelsUniv_sublist
#print axioms BinaryBasis.selectLabelsUniv_length_le_card
#print axioms BinaryBasis.selectLabelsUniv_representative
#print axioms BinaryBasis.mem_rootedColorings
#print axioms BinaryBasis.selectBoundaryRepresentatives_sublist
#print axioms BinaryBasis.selectBoundaryRepresentatives_length_le
#print axioms BinaryBasis.selectBoundaryRepresentatives_connected
