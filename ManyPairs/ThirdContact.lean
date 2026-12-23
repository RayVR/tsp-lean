import SearchLaw.Groups

/-!
# Select a link at the third contact with a vertex
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r v : V} {F U A : Finset V} {D : Finset E}

/-- At most one edge from each vertex goes to a selected neighbor.
The selected vertices can include both ends of an edge. -/
def SeparateNeighbors (g : E → V × V) (F : Finset V) : Prop :=
  ∀ r, ((star g r).filter fun e => ∃ x ∈ F, x ≠ r ∧ e ∈ star g x).card ≤ 1

omit [DecidableEq E] in
private theorem star_other {e : E} (hh : g e = (r,v) ∨ g e = (v,r))
    (hv : v ≠ r) : e ∈ star g r ∧ e ∈ star g v := by
  rcases hh with h|h <;> simp [star,h,hv,hv.symm]

omit [DecidableEq E] in
private theorem same_neighbor {e : E} {x : V} (hh : g e = (r,v) ∨ g e = (v,r))
    (hx : e ∈ star g x) (hne : x ≠ r) : x = v := by
  rcases hh with h|h <;> simp [star,h,Ne.symm hne] at hx <;> exact hx.symm

omit [DecidableEq E] in
private theorem next_edge (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : r ∉ U) {e : E} (he : e ∈ inside g (insert r U) ∧ e ∉ inside g U) :
    e ∈ star g r := by
  obtain ⟨x,hx,h⟩ := next_vertex he.1 he.2 (hl e)
  exact (star_other h (fun eq => hr (eq ▸ hx))).1

private theorem after_contact (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : SeparateNeighbors g F) (hr : r ∉ U) (hv : v ∈ U) (hf : v ∈ F)
    {e : E} (he : g e = (r,v) ∨ g e = (v,r)) :
    (star g v ∩ inside g (insert r U)).card = (star g v ∩ inside g U).card + 1 := by
  have hn : v ≠ r := fun h => hr (h ▸ hv)
  have ha := star_other he hn
  have hset : star g v ∩ inside g (insert r U) = insert e (star g v ∩ inside g U) := by
    ext a
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨hav,hat⟩ := mem_inter.mp h
      by_cases hu : a ∈ inside g U
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hav,hu⟩)
      have hdr := next_edge hl hr ⟨hat,hu⟩
      exact mem_insert.mpr (Or.inl (card_le_one.mp (hs r) a
        (mem_filter.mpr ⟨hdr,v,hf,hn,hav⟩) e (mem_filter.mpr ⟨ha.1,v,hf,hn,ha.2⟩)))
    · rcases mem_insert.mp h with rfl|hm
      · exact mem_inter.mpr ⟨ha.2,by rcases he with h|h <;> simp [h,hv]⟩
      obtain ⟨hav,hau⟩ := mem_inter.mp hm
      obtain ⟨h₁,h₂⟩ := mem_inside.mp hau
      exact mem_inter.mpr ⟨hav,mem_inside.mpr ⟨mem_insert_of_mem h₁,mem_insert_of_mem h₂⟩⟩
  rw [hset,card_insert_of_not_mem]
  rcases he with h|h <;> simp [h,hr]

/-- When two or more links are available, enter a selected vertex
if it has just one edge to the rest of the component. Otherwise defer it. -/
theorem third_neighbor_link (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hs : SeparateNeighbors g F) (hr : r ∉ U)
    (hd : ∀ x ∈ U, x ∈ F → 2 ≤ (star g x ∩ inside g (insert r U)).card)
    (hD : D = inside g (insert r U) \ inside g U) (hne : D.Nonempty) :
    ∃ e ∈ D, ∃ v ∈ U, (g e = (r,v) ∨ g e = (v,r)) ∧
      (v ∈ F → 1 ≤ (star g v ∩ inside g U).card ∧
        (D.card = 1 ∨ (star g v ∩ inside g U).card = 1)) ∧
      (∀ x ∈ U.erase v, x ∈ F → 2 ≤ (star g x ∩ inside g U).card) := by
  have link (e) (he : e ∈ D) : ∃ v ∈ U, (g e = (r,v) ∨ g e = (v,r)) := by
    rw [hD,mem_sdiff] at he
    exact next_vertex he.1 he.2 (hl e)
  have heq (x) (hx : x ∈ U) (hf : x ∈ F)
      (hsml : (star g x ∩ inside g U).card < 2) :
      ∃ a ∈ D, (g a = (r,x) ∨ g a = (x,r)) := by
    by_contra ht
    have hi : star g x ∩ inside g (insert r U) ⊆ star g x ∩ inside g U := by
      intro a ha
      obtain ⟨hsx,hi⟩ := mem_inter.mp ha
      refine mem_inter.mpr ⟨hsx,?_⟩
      by_contra hh
      have haD : a ∈ D := hD.symm ▸ mem_sdiff.mpr ⟨hi,hh⟩
      obtain ⟨y,_,hy⟩ := link a haD
      exact ht ⟨a,haD,(same_neighbor hy hsx (fun h => hr (h ▸ hx))).symm ▸ hy⟩
    exact (not_le.mpr hsml) ((hd x hx hf).trans (card_le_card hi))
  by_cases h : ∃ x ∈ U, x ∈ F ∧ (star g x ∩ inside g U).card < 2
  · obtain ⟨v,hv,hf,hv'⟩ := h
    obtain ⟨e,he,hg⟩ := heq v hv hf hv'
    refine ⟨e,he,v,hv,hg,fun _ => ?_,?_⟩
    · have := after_contact hl hs hr hv hf hg
      have := hd v hv hf
      omega
    intro x hx hf'
    obtain ⟨hn,hx'⟩ := mem_erase.mp hx
    by_contra! hi
    obtain ⟨a,_,ha⟩ := heq x hx' hf' hi
    have hrx : x ≠ r := fun h => hr (h ▸ hx')
    have hrv : v ≠ r := fun h => hr (h ▸ hv)
    have h₁ := star_other ha hrx
    have h₂ := star_other hg hrv
    have h₃ := card_le_one.mp (hs r) a (mem_filter.mpr ⟨h₁.1,x,hf',hrx,h₁.2⟩)
      e (mem_filter.mpr ⟨h₂.1,v,hf,hrv,h₂.2⟩)
    exact hn (same_neighbor hg (h₃ ▸ h₁.2) hrx)
  push_neg at h
  have hd' (v) (hv : v ∈ U) (hf : v ∈ F) : 2 ≤ (star g v ∩ inside g U).card :=
    h v hv hf
  by_cases hgood : ∃ a ∈ D, ∃ v ∈ U, (g a = (r,v) ∨ g a = (v,r)) ∧ v ∉ F
  · obtain ⟨e,he,v,hv,hg,hf⟩ := hgood
    exact ⟨e,he,v,hv,hg,fun h => (hf h).elim,fun x hx => hd' x (mem_erase.mp hx).2⟩
  push_neg at hgood
  have hsmall : D ⊆ (star g r).filter fun e => ∃ x ∈ F, x ≠ r ∧ e ∈ star g x := by
    intro e he
    obtain ⟨x,hx,hg⟩ := link e he
    have hx' : x ≠ r := fun h => hr (h ▸ hx)
    have ha := star_other hg hx'
    exact mem_filter.mpr ⟨ha.1,x,hgood e he x hx hg,hx',ha.2⟩
  obtain ⟨e,he⟩ := hne
  obtain ⟨v,hv,hg⟩ := link e he
  have hle := (card_le_card hsmall).trans (hs r)
  have hlb := card_pos.mpr (show D.Nonempty from ⟨e,he⟩)
  exact ⟨e,he,v,hv,hg,fun hf => ⟨le_trans (by decide) (hd' v hv hf),Or.inl (by omega)⟩,
    fun x hx => hd' x (mem_erase.mp hx).2⟩

#print axioms third_neighbor_link

end
end RailBridge.Paired
