import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic

namespace PrismForest
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev V (I : Type*) := I × Bool

def vertical (u v : V I) : Prop := u.1 = v.1 ∧ u.2 ≠ v.2

def horizontal (u v : V I) : Prop := u.1 ≠ v.1 ∧ u.2 = v.2

def picked (S : Finset (V I × V I)) (u v : V I) : Prop :=
  (u,v) ∈ S ∨ (v,u) ∈ S

def fixed (S : Finset (V I × V I)) (u v : V I) : Prop :=
  vertical u v ∨ picked S u v

def free (S : Finset (V I × V I)) (u : V I) : Prop :=
  ∀ v, picked S u v → u.2 ≠ v.2

def linked (S : Finset (V I × V I)) (u v : V I) : Prop :=
  ∀ f : V I → Bool, (∀ x y, fixed S x y → f x = f y) → f u = f v

noncomputable def part (S : Finset (V I × V I)) (u : V I) : Finset (V I) := by
  classical
  exact univ.filter (linked S u)

noncomputable def parts (S : Finset (V I × V I)) : Finset (Finset (V I)) := by
  classical
  exact univ.image (part S)

omit [Fintype I] [DecidableEq I] in
theorem linked_refl (S : Finset (V I × V I)) (u : V I) : linked S u u := by
  intro f hf
  rfl

omit [Fintype I] [DecidableEq I] in
theorem linked_symm {S : Finset (V I × V I)} {u v : V I} :
    linked S u v → linked S v u := by
  intro h f hf
  exact (h f hf).symm

omit [Fintype I] [DecidableEq I] in
theorem linked_trans {S : Finset (V I × V I)} {u v w : V I} :
    linked S u v → linked S v w → linked S u w := by
  intro huv hvw f hf
  exact (huv f hf).trans (hvw f hf)

omit [Fintype I] [DecidableEq I] in
theorem linked_equivalence (S : Finset (V I × V I)) : Equivalence (linked S) :=
  ⟨(fun u => linked_refl S u : Reflexive (linked S)),
    (fun u v h => linked_symm (S := S) (u := u) (v := v) h : Symmetric (linked S)),
    (fun u v w h₁ h₂ => linked_trans (S := S) (u := u) (v := v) (w := w) h₁ h₂ :
      Transitive (linked S))⟩

omit [Fintype I] [DecidableEq I] in
theorem fixed_linked {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v) :
    linked S u v := by
  intro f hf
  exact hf u v h

omit [DecidableEq I] in
@[simp] theorem mem_part {S : Finset (V I × V I)} {u v : V I} :
    v ∈ part S u ↔ linked S u v := by
  classical
  simp [part]

omit [DecidableEq I] in
theorem part_eq_iff_linked {S : Finset (V I × V I)} {u v : V I} :
    part S u = part S v ↔ linked S u v := by
  constructor
  · intro h
    have : v ∈ part S v := mem_part.mpr (linked_refl S v)
    rw [← h] at this
    exact mem_part.mp this
  · intro huv
    ext x
    simp only [mem_part]
    constructor
    · exact fun hux => linked_trans (linked_symm huv) hux
    · exact fun hvx => linked_trans huv hvx

omit [DecidableEq I] in
theorem linked_of_part_eq {S : Finset (V I × V I)} {u v : V I}
    (h : part S u = part S v) : linked S u v :=
  part_eq_iff_linked.mp h

omit [DecidableEq I] in
theorem part_nonempty (S : Finset (V I × V I)) (u : V I) : (part S u).Nonempty :=
  ⟨u,mem_part.mpr (linked_refl S u)⟩

omit [DecidableEq I] in
theorem part_disjoint {S : Finset (V I × V I)} {u v : V I} (h : ¬ linked S u v) :
    Disjoint (part S u) (part S v) := by
  rw [disjoint_left]
  intro x hux hvx
  exact h (linked_trans (mem_part.mp hux) (linked_symm (mem_part.mp hvx)))

theorem mem_parts (S : Finset (V I × V I)) (u : V I) : part S u ∈ parts S := by
  classical
  exact mem_image.mpr ⟨u,mem_univ _,rfl⟩

theorem parts_cover (S : Finset (V I × V I)) : (parts S).biUnion id = univ := by
  classical
  apply eq_univ_of_forall
  intro u
  exact mem_biUnion.mpr ⟨part S u,mem_parts S u,mem_part.mpr (linked_refl S u)⟩

omit [DecidableEq I] in
theorem fixed_part_eq {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v) :
    part S u = part S v :=
  part_eq_iff_linked.mpr (fixed_linked h)

theorem fixed_in_part {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v) :
    ∃ P ∈ parts S, u ∈ P ∧ v ∈ P := by
  refine ⟨part S u,mem_parts S u,mem_part.mpr (linked_refl S u),?_⟩
  exact mem_part.mpr (fixed_linked h)

omit [Fintype I] in
private theorem fixed_insert_iff {S : Finset (V I × V I)} {u v x y : V I} :
    fixed (insert (u,v) S) x y ↔
      fixed S x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [fixed,picked,mem_insert,Prod.mk.injEq]
  tauto

omit [Fintype I] in
private theorem linked_mono_insert {S : Finset (V I × V I)} {u v x y : V I}
    (h : linked S x y) : linked (insert (u,v) S) x y := by
  intro f hf
  apply h f
  intro a b hab
  exact hf a b (fixed_insert_iff.mpr (Or.inl hab))

omit [Fintype I] in
private theorem insert_endpoints_linked {S : Finset (V I × V I)} {u v : V I} :
    linked (insert (u,v) S) u v :=
  fixed_linked (fixed_insert_iff.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))

omit [Fintype I] [DecidableEq I] in
private theorem union_linked_iff {S : Finset (V I × V I)} {u v : V I} :
    ∀ x y, fixed S x y →
      ((linked S u x ∨ linked S v x) ↔ (linked S u y ∨ linked S v y)) := by
  intro x y hxy
  have hlink := fixed_linked hxy
  constructor
  · rintro (h|h)
    · exact Or.inl (linked_trans h hlink)
    · exact Or.inr (linked_trans h hlink)
  · rintro (h|h)
    · exact Or.inl (linked_trans h (linked_symm hlink))
    · exact Or.inr (linked_trans h (linked_symm hlink))

omit [Fintype I] [DecidableEq I] in
private theorem single_linked_iff {S : Finset (V I × V I)} {x : V I} :
    ∀ a b, fixed S a b → (linked S x a ↔ linked S x b) := by
  intro a b hab
  have hlink := fixed_linked hab
  exact ⟨fun h => linked_trans h hlink,fun h => linked_trans h (linked_symm hlink)⟩

theorem part_insert_of_endpoint {S : Finset (V I × V I)} {u v x : V I}
    (hx : linked S x u ∨ linked S x v) :
    part (insert (u,v) S) x = part S u ∪ part S v := by
  classical
  ext y
  simp only [mem_part,mem_union]
  constructor
  · intro hxy
    by_contra hnot
    push_neg at hnot
    let f := fun z => decide (linked S u z ∨ linked S v z)
    have hf : ∀ a b, fixed (insert (u,v) S) a b → f a = f b := by
      intro a b hab
      rcases fixed_insert_iff.mp hab with hab|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · apply Bool.eq_iff_iff.mpr
        simp only [f,decide_eq_true_eq]
        exact union_linked_iff a b hab
      · simp [f,linked_refl]
      · simp [f,linked_refl]
    have hfx : f x = true := by
      simp only [f,decide_eq_true_eq]
      rcases hx with h|h
      · exact Or.inl (linked_symm h)
      · exact Or.inr (linked_symm h)
    have hfy : f y = false := by simp [f,hnot]
    exact Bool.noConfusion (hfx.symm.trans ((hxy f hf).trans hfy))
  · intro hy
    rcases hx with hxu|hxv <;> rcases hy with huy|hvy
    · exact linked_trans (linked_mono_insert hxu)
        (linked_mono_insert huy)
    · exact linked_trans (linked_trans (linked_mono_insert hxu) insert_endpoints_linked)
        (linked_mono_insert hvy)
    · exact linked_trans (linked_trans (linked_mono_insert hxv) (linked_symm insert_endpoints_linked))
        (linked_mono_insert huy)
    · exact linked_trans (linked_mono_insert hxv)
        (linked_mono_insert hvy)

theorem part_insert_of_other {S : Finset (V I × V I)} {u v x : V I}
    (hx : ¬ linked S x u) (hx' : ¬ linked S x v) :
    part (insert (u,v) S) x = part S x := by
  classical
  ext y
  simp only [mem_part]
  constructor
  · intro hxy
    by_contra hnot
    let f := fun z => decide (linked S x z)
    have hf : ∀ a b, fixed (insert (u,v) S) a b → f a = f b := by
      intro a b hab
      rcases fixed_insert_iff.mp hab with hab|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · apply Bool.eq_iff_iff.mpr
        simp only [f,decide_eq_true_eq]
        exact single_linked_iff a b hab
      · simp [f,hx,hx']
      · simp [f,hx,hx']
    have hfx : f x = true := by simp [f,linked_refl]
    have hfy : f y = false := by simp [f,hnot]
    exact Bool.noConfusion (hfx.symm.trans ((hxy f hf).trans hfy))
  · exact linked_mono_insert

theorem parts_insert (S : Finset (V I × V I)) (u v : V I) :
    parts (insert (u,v) S) =
      insert (part S u ∪ part S v) (((parts S).erase (part S u)).erase (part S v)) := by
  classical
  ext P
  simp only [parts,mem_image,mem_univ,true_and,mem_insert,mem_erase]
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hxu : linked S x u
    · exact Or.inl (part_insert_of_endpoint (Or.inl hxu))
    · by_cases hxv : linked S x v
      · exact Or.inl (part_insert_of_endpoint (Or.inr hxv))
      · right
        rw [part_insert_of_other hxu hxv]
        refine ⟨?_,?_,x,rfl⟩
        · intro h
          exact hxv (part_eq_iff_linked.mp h)
        · intro h
          exact hxu (part_eq_iff_linked.mp h)
  · rintro (hP|⟨hPv,hPu,x,rfl⟩)
    · refine ⟨u,?_⟩
      rw [part_insert_of_endpoint (Or.inl (linked_refl S u))]
      exact hP.symm
    · have hxu : ¬ linked S x u := fun h => hPu (part_eq_iff_linked.mpr h)
      have hxv : ¬ linked S x v := fun h => hPv (part_eq_iff_linked.mpr h)
      exact ⟨x,part_insert_of_other hxu hxv⟩

omit [Fintype I] in
theorem free_insert_horizontal {S : Finset (V I × V I)} {u v x : V I}
    (h : horizontal u v) :
    free (insert (u,v) S) x ↔ free S x ∧ x ≠ u ∧ x ≠ v := by
  constructor
  · intro hx
    refine ⟨?_,?_,?_⟩
    · intro y hy
      apply hx y
      rcases hy with hy|hy
      · exact Or.inl (mem_insert_of_mem hy)
      · exact Or.inr (mem_insert_of_mem hy)
    · intro hxu
      subst x
      exact (hx v (by simp [picked])) h.2
    · intro hxv
      subst x
      exact (hx u (by simp [picked])) h.2.symm
  · rintro ⟨hx,hxu,hxv⟩ y hy
    simp only [picked,mem_insert,Prod.mk.injEq] at hy
    rcases hy with (hnew|hy)|(hnew|hy)
    · exact (hxu hnew.1).elim
    · exact hx y (Or.inl hy)
    · exact (hxv hnew.2).elim
    · exact hx y (Or.inr hy)

omit [Fintype I] in
private theorem linked_empty_iff {u v : V I} : linked ∅ u v ↔ u.1 = v.1 := by
  constructor
  · intro h
    let f := fun x : V I => decide (x.1 = u.1)
    have hf : ∀ x y, fixed ∅ x y → f x = f y := by
      intro x y hxy
      simp only [fixed,picked,not_mem_empty,or_false] at hxy
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      exact ⟨fun h => hxy.1.symm.trans h,fun h => hxy.1.trans h⟩
    have hu : f u = true := by simp [f]
    have hv : f v = true := (h f hf).symm.trans hu
    have hv' : v.1 = u.1 := by simpa [f] using hv
    exact hv'.symm
  · intro h f hf
    by_cases hb : u.2 = v.2
    · exact congrArg f (Prod.ext h hb)
    · exact hf u v (Or.inl ⟨h,hb⟩)

theorem part_empty (u : V I) : part ∅ u = {u,(u.1,!u.2)} := by
  ext x
  simp only [mem_part,linked_empty_iff,mem_insert,mem_singleton]
  rcases u with ⟨i,b⟩
  rcases x with ⟨j,c⟩
  cases b <;> cases c <;> simp [eq_comm]

#print axioms linked_equivalence
#print axioms part_eq_iff_linked
#print axioms part_disjoint
#print axioms parts_cover
#print axioms fixed_in_part
#print axioms part_insert_of_endpoint
#print axioms part_insert_of_other
#print axioms parts_insert
#print axioms free_insert_horizontal
#print axioms part_empty

end PrismForest
