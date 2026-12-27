import SixBlocks.OddRoom

/-!
# A perfect matching from disjoint odd sets

Use a largest tight family. Match each member to a different outside vertex.
The smaller problems on the members are independent.
-/

namespace RailBridge.SixBlock
open Finset
noncomputable section

variable {V : Type} [DecidableEq V] {r : V → V → Prop}
    {s t a : Finset V} {F G : Finset (Finset V)}

/-- A perfect matching in the relation on a finite set. -/
def Partners (r : V → V → Prop) (s : Finset V) : Prop :=
  ∃ f : V → V, ∀ v ∈ s, f v ∈ s ∧ f (f v) = v ∧ r v (f v)

omit [DecidableEq V] in
theorem Partners.empty : Partners r ∅ := ⟨id,by simp⟩

theorem Partners.join (hs : Partners r s) (ht : Partners r t) (hd : Disjoint s t) :
    Partners r (s ∪ t) := by
  obtain ⟨f,hf⟩ := hs
  obtain ⟨g,hg⟩ := ht
  refine ⟨fun x => if x ∈ s then f x else g x,fun v hv => ?_⟩
  rcases mem_union.mp hv with h|h
  · obtain ⟨ha,hb,hc⟩ := hf v h
    simp [h,ha,hb,hc]
  · obtain ⟨ha,hb,hc⟩ := hg v h
    simp [disjoint_right.mp hd h,disjoint_right.mp hd ha,ha,hb,hc]

theorem Partners.adjoin (hr : ∀ ⦃x y⦄, r x y → r y x)
    {x y : V} (hx : x ∈ a) (hy : y ∉ a) (ha : Partners r (a.erase x)) (hxy : r x y) :
    Partners r (insert y a) := by
  have hn : y ≠ x := fun h => hy (h ▸ hx)
  have hp : Partners r {y,x} := by
    refine ⟨fun v => if v = y then x else y,?_⟩
    simp [hn,Ne.symm hn,hxy,hr hxy]
  have hu : ({y,x} : Finset V) ∪ a.erase x = insert y a := by
    ext v
    by_cases h : v = x
    · simp [h,hx]
    simp [h]
  rw [← hu]
  exact hp.join ha (by simp [hy])

theorem Partners.all {I : Type} [DecidableEq I] (X : Finset I) (T : I → Finset V)
    (hp : ∀ i ∈ X, Partners r (T i)) (hd : (X : Set I).PairwiseDisjoint T) :
    Partners r (X.biUnion T) := by
  induction X using Finset.induction_on with
  | empty => simpa using (Partners.empty (V := V) (r := r))
  | @insert i X hi ih =>
    rw [biUnion_insert]
    refine (hp i (mem_insert_self _ _)).join (ih
      (fun j hj => hp j (mem_insert_of_mem hj)) (fun _ ha _ hb => hd
        (mem_insert_of_mem ha) (mem_insert_of_mem hb))) ?_
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp hw
    exact disjoint_left.mp (hd (show i ∈ insert i X from mem_insert_self _ _)
      (show j ∈ insert i X from mem_insert_of_mem hj) (fun h => hi (h ▸ hj))) hv hvj

/-- Tutte's condition in the form of a cost bound for disjoint odd sets. -/
theorem Room.partners (hr : ∀ ⦃x y⦄, r x y → r y x) (hs : Room r s) :
    Partners r s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h₀|hn
    · rw [h₀]
      exact Partners.empty
    obtain ⟨F,h,he,hm⟩ := hs.tight hn
    obtain ⟨f,hi,hf⟩ := hs.neighbors hr h
    let T (a : F) := insert (f a) a.val
    have xin (a : F) := (mem_sdiff.mp (hf a).1).1
    have xout (a : F) (b : F) : f a ∉ b.val := fun hb =>
      (mem_sdiff.mp (hf a).1).2 (mem_biUnion.mpr ⟨b.val,b.property,hb⟩)
    have hd : (↑(univ : Finset F) : Set F).PairwiseDisjoint T := by
      intro a _ b _ hab
      refine disjoint_left.mpr fun x hx hy => ?_
      rcases mem_insert.mp hx with rfl|h₁ <;> rcases mem_insert.mp hy with h₂|h₂
      · exact hab (hi h₂)
      · exact xout a b h₂
      · exact xout b a (h₂ ▸ h₁)
      · exact (h.apart _ a.property _ b.property (fun e => hab (Subtype.ext e)) x h₁ x h₂).1 rfl
    have ht : univ.biUnion T = s := by
      apply eq_of_subset_of_card_le (biUnion_subset.mpr fun a _ =>
        insert_subset (xin a) (h.sub _ a.property))
      have ha (a : F) : (T a).card = a.val.card + 1 := by simp [T,xout a a]
      rw [card_biUnion hd]
      simp_rw [ha]
      rw [← he]
      exact le_of_eq (sum_attach F (fun a => a.card + 1)).symm
    rw [← ht]
    apply Partners.all _ _ _ hd
    intro a _
    obtain ⟨v,hv,hrv⟩ := (hf a).2
    have hsub : a.val.erase v ⊂ s := ⟨(erase_subset _ _).trans (h.sub _ a.property),
      fun ha => not_mem_erase v _ (ha (h.sub _ a.property hv))⟩
    exact Partners.adjoin hr hv (xout a a) (ih _ hsub (hs.erase hr h he hm a.property hv)) hrv

#print axioms Room.partners

end
end RailBridge.SixBlock
