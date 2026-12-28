import SparseCuts.Face

/-!
# A set that prevents the addition of a vertex

The set can contain other vertices. Only one of its faces must prevent the addition.
If a face is minimal for this property, each of its vertices can take the same role.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section


open StableTrees
variable {E : Type} [Fintype E] [DecidableEq E]

variable {P Q : Finset E → Prop} {D T U F : Finset E} {a b : E}

def ClosedDown (P : Finset E → Prop) := ∀ S T : Finset E, S ⊆ T → P T → P S

def Blocks (P : Finset E → Prop) (D : Finset E) (a : E) :=
  a ∈ D ∨ ∃ F ⊆ D, P F ∧ ¬ P (insert a F)

omit [Fintype E] in
theorem Blocks.mono (h : Blocks P D a) (hd : D ⊆ T) : Blocks P T a := by
  rcases h with h | ⟨F,hf,hp,h⟩
  · exact .inl (hd h)
  exact .inr ⟨F,hf.trans hd,hp,h⟩

def Extends (P Q : Finset E → Prop) (T D : Finset E) :=
  ∀ S, Q S → ∀ a ∈ T, ¬ Blocks P (D ∪ S) a → Q (insert a S)

omit [Fintype E] in
theorem Extends.grow (h : Extends P Q T D) (hd : D ⊆ U) : Extends P Q T U :=
  fun S hs x hx he => h S hs x hx fun hb => he (hb.mono (union_subset_union hd Subset.rfl))

omit [Fintype E] in
theorem Extends.link (h : Extends P Q T D) :
    Extends P (link Q F) T (D ∪ F) := by
  intro S hs a ha he
  refine ⟨?_,disjoint_insert_right.mpr ⟨fun hm => he (.inl
    (mem_union_left _ (mem_union_right _ hm))),hs.2⟩⟩
  rw [union_insert]
  exact h _ hs.1 a ha (by rwa [union_assoc] at he)

omit [Fintype E] in
theorem ClosedDown.link (h : ClosedDown Q) : ClosedDown (link Q F) := by
  intro S U hs hu
  exact ⟨h _ _ (union_subset_union Subset.rfl hs) hu.1,Disjoint.mono_right hs hu.2⟩

omit [Fintype E] in
theorem exchange (hp : ClosedDown P) (ha : a ∉ F)
    (hf : Blocks P (D ∪ F) a) (_hb : b ∈ F)
    (h : ¬ Blocks P (D ∪ F.erase b) a) :
    Blocks P (insert a D ∪ F.erase b) b := by
  rcases hf with hx|⟨S,hs,hpS,hn⟩
  · exact (h (.inl (mem_union_left _ ((mem_union.mp hx).resolve_right ha)))).elim
  have hx : S.erase b ⊆ D ∪ F.erase b := by
    intro x hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    exact (mem_union.mp (hs hm)).imp id (fun hf => mem_erase.mpr ⟨hne,hf⟩) |>.elim
      (mem_union_left _) (mem_union_right _)
  have hS : P (S.erase b) := hp _ _ (erase_subset _ _) hpS
  have h' : P (insert a (S.erase b)) := by_contra fun h' =>
    h (.inr ⟨_,hx,hS,h'⟩)
  refine .inr ⟨insert a (S.erase b),?_,h',?_⟩
  · rw [insert_union]
    exact insert_subset_insert a hx
  intro he
  apply hn
  apply hp _ _ _ he
  rw [insert_comm]
  exact insert_subset_insert a (by
    intro x hxx
    by_cases he : x = b
    · exact mem_insert.mpr (.inl he)
    exact mem_insert_of_mem (mem_erase.mpr ⟨he,hxx⟩))

omit [Fintype E] in
/-- A minimal obstruction gives the condition for every deletion. -/
theorem witness (hp : ClosedDown P) (ha : ¬Blocks P D a)
    (hs : a ∉ U) (hu : Blocks P (D ∪ U) a) :
    ∃ F ⊆ U, F.Nonempty ∧ ∀ b ∈ F, Blocks P (insert a D ∪ F.erase b) b := by
  classical
  let bad := U.powerset.filter (fun F => Blocks P (D ∪ F) a)
  obtain ⟨F,hf,hmin⟩ := exists_min_image bad card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hu⟩⟩
  obtain ⟨hu',hf⟩ := mem_filter.mp hf
  have hfu := mem_powerset.mp hu'
  refine ⟨F,hfu,nonempty_iff_ne_empty.mpr (by rintro rfl; simp [ha] at hf),?_⟩
  intro b hb
  apply exchange hp (fun hx => hs (hfu hx)) hf hb
  exact fun h => not_le_of_gt (card_lt_card (erase_ssubset hb))
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hfu),h⟩))

omit [Fintype E] in
theorem Extends.delete (he : Extends P Q T D)
    (hf : ∀ b ∈ F, Blocks P (D ∪ F.erase b) b) :
    Extends P (fun S => Q S ∧ ¬ F ⊆ S) T D := by
  intro S hs a ha h
  refine ⟨he _ hs.1 a ha h,fun hsub => ?_⟩
  by_cases ham : a ∈ F
  · apply h
    apply (hf a ham).mono
    apply union_subset_union Subset.rfl
    intro x hx
    exact (mem_insert.mp (hsub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  exact hs.2 fun x hx => (mem_insert.mp (hsub hx)).resolve_left (by rintro rfl; contradiction)

#print axioms witness

end
end RailBridge.SparseCuts
