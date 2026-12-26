import TenCutHeads

/-!
# A conflict at one child forces crossing cuts

Suppose an edge set has all five ports of one class at a child.
At every vertex in the difference it takes all or none of the star.
Separate the two groups. Unless the same class persists at the parent,
the two new cuts cross.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

omit [Fintype V] in
private theorem split_border (g : E → V × V) (F : Finset E) (X : Finset V) :
    (F ∩ border g X).card + (Fᶜ ∩ border g X).card = (border g X).card := by
  rw [inter_comm F,inter_comm Fᶜ,← sdiff_eq_inter_compl]
  exact card_inter_add_card_sdiff _ _

omit [Fintype V] in
theorem other_ports {b : Bool} (h : F ∩ border g X = ports g z X b) :
    Fᶜ ∩ border g X = ports g z X (!b) := by
  ext e
  have he := Finset.ext_iff.mp h e
  by_cases hm : e ∈ border g X
  · simp only [ports,mem_filter,mem_inter,hm,mem_compl,true_and,and_true] at he ⊢
    rw [he]
    cases shade g z X e <;> cases b <;> decide
  simp [ports,hm]

theorem Mixed.other (h : Mixed g z C (F ∩ border g C)) (hc : Relevant g z r C) :
    Mixed g z C (Fᶜ ∩ border g C) := by
  refine ⟨inter_subset_right,?_,?_⟩
  · have := split_border g F C
    have := h.2.1
    have := hc.1.2.2
    omega
  intro b hb
  exact h.2.2 (!b) (by simpa only [compl_compl] using other_ports hb)

omit [Fintype V] [DecidableEq E] in
theorem shade_mono {e : E} (hx : X ⊆ C) (he : e ∈ border g X) (he' : e ∈ border g C) :
    shade g z X e = shade g z C e := by
  rw [mem_border] at he he'
  unfold shade
  by_cases h : (g e).1 ∈ X
  · simp [h,hx h]
  have ht : (g e).2 ∈ X := by tauto
  have hn : (g e).1 ∉ C := fun ha => he' (iff_of_true ha (hx ht))
  simp [h,hn]

/-- Include the child and the vertices where the edge set takes no incident edge. -/
def branch (g : E → V × V) (C X : Finset V) (F : Finset E) :=
  C.filter fun v => v ∈ X ∨ Disjoint (star g v) F

omit [Fintype V] in
private theorem branch_border (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : X ⊆ C)
    (hstar : ∀ v ∈ C, v ∉ X → star g v ⊆ F ∨ Disjoint (star g v) F) :
    F ∩ border g (branch g C X F) = F ∩ border g X ∧
    Fᶜ ∩ border g (branch g C X F) = Fᶜ ∩ border g C := by
  have hin {e v} (he : e ∈ F) (hv : e ∈ star g v) :
      v ∈ branch g C X F ↔ v ∈ X := by
    refine ⟨fun h => (mem_filter.mp h).2.resolve_right
      (fun hd => disjoint_left.mp hd hv he),fun h => mem_filter.mpr ⟨hx h,.inl h⟩⟩
  have hout {e v} (he : e ∉ F) (hv : e ∈ star g v) :
      v ∈ branch g C X F ↔ v ∈ C := by
    refine ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,?_⟩⟩
    by_cases h' : v ∈ X
    · exact Or.inl h'
    exact Or.inr ((hstar v h h').resolve_left (fun hs => he (hs hv)))
  constructor
  · ext e
    by_cases h : e ∈ F
    · simp only [mem_inter,mem_border,hin h (star_left hl e),hin h (star_right hl e)]
    simp [h]
  ext e
  by_cases h : e ∈ F
  · simp [h]
  simp only [mem_inter,mem_border,hout h (star_left hl e),hout h (star_right hl e)]

private theorem branch_large (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : X ⊆ C)
    (hc : Relevant g z r C) (ht : Mixed g z C (F ∩ border g C)) (hu : Relevant g z r X)
    {b : Bool} (hp : F ∩ border g X = ports g z X b)
    (hstar : ∀ v ∈ C, v ∉ X → star g v ⊆ F ∨ Disjoint (star g v) F) :
    Large g (branch g C X F) ∧ X ⊆ branch g C X F ∧
      branch g C X F ⊆ C ∧ branch g C X F ≠ C := by
  obtain ⟨h₁,h₂⟩ := branch_border hl hx hstar
  have hsub : X ⊆ branch g C X F :=
    fun _ h => mem_filter.mpr ⟨hx h,.inl h⟩
  have ho : branch g C X F ⊆ C := filter_subset _ _
  have hco : Cᶜ ⊆ (branch g C X F)ᶜ :=
    fun _ h => mem_compl.mpr (fun h' => mem_compl.mp h (ho h'))
  refine ⟨⟨hu.1.1.trans (card_le_card hsub),hc.1.2.1.trans (card_le_card hco),?_⟩,hsub,ho,?_⟩
  · rw [← split_border g F,h₁,h₂,hp,hu.2.2 b,(ht.other hc).2.1]
  intro he
  rw [he] at h₁
  apply ht.2.2 b
  apply eq_of_subset_of_card_le _ (by rw [hc.2.2,ht.2.1])
  intro e h
  have h' := h₁ ▸ h
  have hm := mem_filter.mp (show e ∈ ports g z X b from hp ▸ h')
  exact mem_filter.mpr ⟨(mem_inter.mp h).2,
    (shade_mono hx hm.1 (mem_inter.mp h).2).symm.trans hm.2⟩

/-- An obstruction supported on one child contradicts the laminar cut property. -/
theorem no_single_conflict (hl : ∀ e, (g e).1 ≠ (g e).2) (hn : Nested g r)
    (hx : X ⊆ C) (hc : Relevant g z r C) (ht : Mixed g z C (F ∩ border g C))
    (hu : Relevant g z r X) {b : Bool} (hp : F ∩ border g X = ports g z X b)
    (hstar : ∀ v ∈ C, v ∉ X → star g v ⊆ F ∨ Disjoint (star g v) F) : False := by
  obtain ⟨h₁,hx₁,hs₁,he₁⟩ := branch_large hl hx hc ht hu hp hstar
  have hstar' (v) (hv : v ∈ C) (h : v ∉ X) :
      star g v ⊆ Fᶜ ∨ Disjoint (star g v) Fᶜ := by
    rcases hstar v hv h with h|h
    · exact .inr (disjoint_left.mpr fun _ hm he => mem_compl.mp he (h hm))
    exact .inl fun _ hm => mem_compl.mpr (disjoint_left.mp h hm)
  obtain ⟨h₂,hx₂,hs₂,he₂⟩ := branch_large hl hx hc (ht.other hc) hu (other_ports hp) hstar'
  have hcover : C ⊆ branch g C X F ∪ branch g C X Fᶜ := by
    intro v hv
    by_cases h : v ∈ X
    · exact mem_union_left _ (hx₁ h)
    rcases hstar v hv h with h'|h'
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,.inr
        (disjoint_left.mpr fun _ hm he => mem_compl.mp he (h' hm))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,.inr h'⟩)
  rcases hn _ _ h₁ h₂ (fun h => hc.2.1 (hs₁ h)) (fun h => hc.2.1 (hs₂ h)) with h|h|h
  · exact he₂ (Subset.antisymm hs₂ (hcover.trans (union_subset h Subset.rfl)))
  · exact he₁ (Subset.antisymm hs₁ (hcover.trans (union_subset Subset.rfl h)))
  obtain ⟨v,hv⟩ := card_pos.mp ((by decide : 0 < 8).trans_le hu.1.1)
  exact disjoint_left.mp h (hx₁ hv) (hx₂ hv)

#print axioms no_single_conflict

end
end RailBridge.Paired.Ten
