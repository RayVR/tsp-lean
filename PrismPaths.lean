import PrismValid
import PathParity

namespace PrismForest
open Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The component value contains the part of a vertex. -/
noncomputable def comp (S : Finset (V I × V I)) (u : V I) : ↑(parts S) :=
  ⟨part S u,mem_parts S u⟩

/-- The fixed-edge indicator has a natural-number value. -/
noncomputable def fixedWeight (S : Finset (V I × V I)) (u v : V I) : ℕ := by
  classical
  exact if fixed S u v then 1 else 0

omit [Fintype I] [DecidableEq I] in
private theorem vertical_symm {u v : V I} (h : vertical u v) : vertical v u :=
  ⟨h.1.symm,Ne.symm h.2⟩

omit [Fintype I] [DecidableEq I] in
private theorem picked_symm {S : Finset (V I × V I)} {u v : V I}
    (h : picked S u v) : picked S v u := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

omit [Fintype I] [DecidableEq I] in
private theorem fixed_symm {S : Finset (V I × V I)} {u v : V I}
    (h : fixed S u v) : fixed S v u := by
  rcases h with h | h
  · exact Or.inl (vertical_symm h)
  · exact Or.inr (picked_symm h)

omit [Fintype I] [DecidableEq I] in
theorem fixedWeight_symm (S : Finset (V I × V I)) (u v : V I) :
    fixedWeight S u v = fixedWeight S v u := by
  classical
  unfold fixedWeight
  apply if_congr
  · exact ⟨fixed_symm,fixed_symm⟩
  · rfl
  · rfl

omit [DecidableEq I] in
theorem Valid.fixed_irrefl {S : Finset (V I × V I)} (hS : Valid S) (u : V I) :
    ¬ fixed S u u := by
  rintro (hvert | hpick)
  · exact hvert.2 rfl
  · rcases hS.allowed u u hpick with hvert | hhoriz
    · exact hvert.2 rfl
    · exact hhoriz.1 rfl

omit [DecidableEq I] in
@[simp] theorem Valid.fixedWeight_diag {S : Finset (V I × V I)}
    (hS : Valid S) (u : V I) : fixedWeight S u u = 0 := by
  classical
  simp [fixedWeight,hS.fixed_irrefl]

omit [Fintype I] [DecidableEq I] in
theorem fixedWeight_pos {S : Finset (V I × V I)} {u v : V I} :
    0 < fixedWeight S u v ↔ fixed S u v := by
  classical
  unfold fixedWeight
  split <;> simp_all

theorem fixedWeight_comp {S : Finset (V I × V I)} {u v : V I}
    (h : 0 < fixedWeight S u v) : comp S u = comp S v := by
  apply Subtype.ext
  exact fixed_part_eq (fixedWeight_pos.mp h)

theorem fixedWeight_conn (S : Finset (V I × V I)) (g : V I → Bool)
    (hg : ∀ u v, 0 < fixedWeight S u v → g u = g v) :
    ∀ u v, comp S u = comp S v → g u = g v := by
  intro u v huv
  have hpart : part S u = part S v := congrArg Subtype.val huv
  apply linked_of_part_eq hpart g
  intro a b hab
  exact hg a b (fixedWeight_pos.mpr hab)

omit [DecidableEq I] in
private theorem Valid.fixed_iff {S : Finset (V I × V I)} (hS : Valid S)
    (u v : V I) :
    fixed S u v ↔ v = (u.1,!u.2) ∨ (picked S u v ∧ u.2 = v.2) := by
  constructor
  · rintro (hvert | hpick)
    · left
      rcases u with ⟨i,b⟩
      rcases v with ⟨j,c⟩
      cases b <;> cases c <;> simp_all [vertical]
    · rcases hS.allowed u v hpick with hvert | hhoriz
      · left
        rcases u with ⟨i,b⟩
        rcases v with ⟨j,c⟩
        cases b <;> cases c <;> simp_all [vertical]
      · exact Or.inr ⟨hpick,hhoriz.2⟩
  · rintro (rfl | ⟨hpick,_⟩)
    · rcases u with ⟨i,b⟩
      cases b
      · apply Or.inl
        exact ⟨rfl,by simp⟩
      · apply Or.inl
        exact ⟨rfl,by simp⟩
    · exact Or.inr hpick

omit [DecidableEq I] in
private theorem Valid.horizontal_count {S : Finset (V I × V I)} (hS : Valid S)
    (u : V I) :
    (∑ v : V I, if picked S u v ∧ u.2 = v.2 then 1 else 0) =
      if free S u then 0 else 1 := by
  classical
  by_cases hfree : free S u
  · rw [if_pos hfree]
    apply sum_eq_zero
    intro v _
    by_cases hp : picked S u v ∧ u.2 = v.2
    · exact (hfree v hp.1 hp.2).elim
    · simp [hp]
  · rw [if_neg hfree]
    unfold free at hfree
    push_neg at hfree
    obtain ⟨v,hpick,hrow⟩ := hfree
    rw [sum_eq_single v]
    · simp [hpick,hrow]
    · intro w _ hw
      by_cases hp : picked S u w ∧ u.2 = w.2
      · exact (hw (hS.unique u w v hp.1 hpick hp.2 hrow)).elim
      · simp [hp]
    · simp

theorem Valid.fixedWeight_degree {S : Finset (V I × V I)} (hS : Valid S)
    (u : V I) :
    (∑ v : V I, fixedWeight S u v) = if free S u then 1 else 2 := by
  classical
  have hpoint (v : V I) : fixedWeight S u v =
      (if v = (u.1,!u.2) then 1 else 0) +
        (if picked S u v ∧ u.2 = v.2 then 1 else 0) := by
    rw [fixedWeight,hS.fixed_iff]
    by_cases hv : v = (u.1,!u.2)
    · subst v
      simp
    · simp [hv]
  simp_rw [hpoint]
  rw [sum_add_distrib,hS.horizontal_count]
  simp
  split <;> simp_all

theorem Valid.ends_card_part {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : (ends S i.val).card = 2 := by
  classical
  rcases mem_image.mp i.property with ⟨u,_,hu⟩
  rw [← hu]
  exact hS.ends_card u

/-- The first end is one selected end of a component. -/
noncomputable def firstEnd {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : V I :=
  Classical.choose (card_eq_two.mp (hS.ends_card_part i))

/-- The last end is the other selected end of a component. -/
noncomputable def lastEnd {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : V I :=
  Classical.choose (Classical.choose_spec (card_eq_two.mp (hS.ends_card_part i)))

theorem Valid.ends_eq {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : ends S i.val = {firstEnd hS i,lastEnd hS i} :=
  (Classical.choose_spec
    (Classical.choose_spec (card_eq_two.mp (hS.ends_card_part i)))).2

theorem Valid.firstEnd_ne_lastEnd {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : firstEnd hS i ≠ lastEnd hS i :=
  (Classical.choose_spec
    (Classical.choose_spec (card_eq_two.mp (hS.ends_card_part i)))).1

private theorem comp_eq_of_mem {S : Finset (V I × V I)} (i : ↑(parts S))
    {u : V I} (hu : u ∈ i.val) : comp S u = i := by
  classical
  apply Subtype.ext
  rcases mem_image.mp i.property with ⟨r,_,hr⟩
  have hlink : linked S r u := by
    rw [← mem_part,hr]
    exact hu
  exact (part_eq_iff_linked.mpr (linked_symm hlink)).trans hr

theorem Valid.comp_firstEnd {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : comp S (firstEnd hS i) = i := by
  apply comp_eq_of_mem i
  exact (mem_ends.mp (show firstEnd hS i ∈ ends S i.val by
    rw [hS.ends_eq i]
    exact mem_insert_self _ _)).1

theorem Valid.comp_lastEnd {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : comp S (lastEnd hS i) = i := by
  apply comp_eq_of_mem i
  exact (mem_ends.mp (show lastEnd hS i ∈ ends S i.val by
    rw [hS.ends_eq i]
    exact mem_insert_of_mem (mem_singleton_self _))).1

theorem Valid.firstEnd_free {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : free S (firstEnd hS i) :=
  (mem_ends.mp (show firstEnd hS i ∈ ends S i.val by
    rw [hS.ends_eq i]
    exact mem_insert_self _ _)).2

theorem Valid.lastEnd_free {S : Finset (V I × V I)} (hS : Valid S)
    (i : ↑(parts S)) : free S (lastEnd hS i) :=
  (mem_ends.mp (show lastEnd hS i ∈ ends S i.val by
    rw [hS.ends_eq i]
    exact mem_insert_of_mem (mem_singleton_self _))).2

theorem Valid.free_iff_ends {S : Finset (V I × V I)} (hS : Valid S)
    (u : V I) :
    free S u ↔ u = firstEnd hS (comp S u) ∨ u = lastEnd hS (comp S u) := by
  constructor
  · intro hfree
    have hu : u ∈ ends S (part S u) :=
      mem_ends.mpr ⟨mem_part.mpr (linked_refl S u),hfree⟩
    change u ∈ ends S (comp S u).val at hu
    rw [hS.ends_eq (comp S u)] at hu
    simpa using hu
  · rintro (hu | hu)
    · have he := hS.firstEnd_free (comp S u)
      rw [← hu] at he
      exact he
    · have he := hS.lastEnd_free (comp S u)
      rw [← hu] at he
      exact he

theorem Valid.fixedWeight_degree_ends {S : Finset (V I × V I)} (hS : Valid S)
    (u : V I) :
    (∑ v : V I, fixedWeight S u v) =
      if u = firstEnd hS (comp S u) ∨ u = lastEnd hS (comp S u) then 1 else 2 := by
  rw [hS.fixedWeight_degree]
  exact if_congr (hS.free_iff_ends u) rfl rfl

/-- The path-parity theorem applies to each prism forest with `Valid S`. -/
theorem Valid.path_parity_cut_bound {S : Finset (V I × V I)} (hS : Valid S)
    (f : V I → Bool) :
    (∑ i : ↑(parts S),
      if (∀ u v, comp S u = i → comp S v = i → f u = f v) then 0
      else if f (firstEnd hS i) ≠ f (lastEnd hS i) then 1 else 2) ≤
      (1 / 2 : ℝ) * ∑ u : V I, ∑ v : V I,
        if f u ≠ f v then (fixedWeight S u v : ℝ) else 0 := by
  exact PathParity.path_parity_cut_bound (fixedWeight S) (fixedWeight_symm S)
    hS.fixedWeight_diag (comp S) (firstEnd hS) (lastEnd hS)
    hS.comp_firstEnd hS.comp_lastEnd hS.firstEnd_ne_lastEnd
    (fun _ _ h => fixedWeight_comp (S := S) h)
    (fixedWeight_conn S) hS.fixedWeight_degree_ends f

#print axioms fixedWeight_symm
#print axioms Valid.fixedWeight_degree
#print axioms fixedWeight_conn
#print axioms Valid.path_parity_cut_bound
end
end PrismForest
