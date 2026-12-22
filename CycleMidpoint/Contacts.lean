import CycleMidpoint.Choice

/-!
# Contacts of cycles in a quartic graph
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}

variable {u : V}

omit [DecidableEq E] in
theorem quartic_even (hq : Quartic g) : EvenState g univ := by
  have h : Parity g (fun _ => false) := by simp [Parity]
  simpa [color] using even_color h hq false

omit [Fintype V] in
theorem degree_union (hd : Disjoint A B) (g : E → V × V) (v : V) :
    ((A ∪ B) ∩ star g v).card = (A ∩ star g v).card + (B ∩ star g v).card := by
  rw [union_inter_distrib_right, card_union_of_disjoint
    ((hd.mono_left inter_subset_left).mono_right inter_subset_left)]

theorem Maximum.full_star (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B)
    (hva : v ∈ vertices g A) (hvb : v ∈ vertices g B) : star g v ⊆ A ∪ B := by
  have heq : (A ∪ B) ∩ star g v = star g v := by
    refine eq_of_subset_of_card_le inter_subset_right ?_
    rw [degree_union (h.separate ha hb hne), (h.circuit ha).degree hl hva,
      (h.circuit hb).degree hl hvb, hq.degree]
  exact heq ▸ inter_subset_left

theorem Maximum.only_two (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A ∈ P) (hb : B ∈ P) (hc : C ∈ P) (hne : A ≠ B)
    (hva : v ∈ vertices g A) (hvb : v ∈ vertices g B) (hvc : v ∈ vertices g C) :
    C = A ∨ C = B := by
  obtain ⟨e, he⟩ := (vertex_iff hl).mp hvc
  rcases mem_union.mp (h.full_star hq hl ha hb hne hva hvb (mem_inter.mp he).2) with he'|he'
  · exact Or.inl (by_contra fun hne =>
      disjoint_left.mp (h.separate hc ha hne) (mem_inter.mp he).1 he')
  · exact Or.inr (by_contra fun hne =>
      disjoint_left.mp (h.separate hc hb hne) (mem_inter.mp he).1 he')

theorem Maximum.partner (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A ∈ P) (hva : v ∈ vertices g A) :
    ∃ B ∈ P, A ≠ B ∧ v ∈ vertices g B := by
  have hs : ¬ star g v ⊆ A := by
    intro hs
    have hv := (h.circuit ha).degree hl hva
    rw [inter_eq_right.mpr hs, hq.degree] at hv
    contradiction
  obtain ⟨e, he, hne⟩ := not_subset.mp hs
  have hcov : e ∈ P.biUnion id := by rw [h.cover (quartic_even hq)]; exact mem_univ _
  obtain ⟨B, hb, heB⟩ := mem_biUnion.mp hcov
  exact ⟨B, hb, fun heq => hne (heq.symm ▸ show e ∈ B from heB),
    (vertex_iff hl).mpr ⟨e, mem_inter.mpr ⟨heB, he⟩⟩⟩

theorem Circuit.arc_through (hc : Circuit g A)
    (hv : v ∈ vertices g A) (hw : w ∈ vertices g A) (hu : u ∈ vertices g A) :
    ∃ B ⊆ A, Ends g B v w ∧ u ∈ vertices g B := by
  obtain ⟨B, hb, he⟩ := hc.arc hv hw
  have hm : u ∈ vertices g B ∪ vertices g (A \ B) := by
    rw [← vertices_union, union_sdiff_of_subset hb]
    exact hu
  rcases mem_union.mp hm with hm|hm
  · exact ⟨B, hb, he, hm⟩
  · exact ⟨_, sdiff_subset, he.rest hb hc.even, hm⟩

theorem Circuit.erase_edge (hc : Circuit g A) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (e : E) : vertices g (A \ {e}) = vertices g A := by
  refine Subset.antisymm (vertices_mono sdiff_subset) ?_
  intro w hw
  apply (vertex_iff hl).mpr
  have h₂ := hc.degree hl hw
  obtain ⟨d, hd, hne⟩ := exists_ne_of_one_lt_card (by omega : 1 < (A ∩ star g w).card) e
  exact ⟨d, mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hd).1, by simpa using hne⟩,
    (mem_inter.mp hd).2⟩⟩


/-- An arc between two contacts meets a common neighbor of the cycles
at most one time. -/
theorem Maximum.arc_contacts (h : Maximum g P) (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A ∈ P) (hb : B ∈ P) (hc : C ∈ P)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hbc' : (vertices g B ∩ vertices g C).Nonempty)
    {X : Finset E} (hx : X ⊆ A) (ex : Ends g X v w) (hne : v ≠ w)
    (hv : v ∈ vertices g B) (hw : w ∈ vertices g B) :
    (vertices g X ∩ vertices g C).card ≤ 1 := by
  obtain ⟨u, hu⟩ := hbc'
  obtain ⟨hub, huc⟩ := mem_inter.mp hu
  have hux : u ∉ vertices g X := by
    intro hux
    exact (h.only_two hq hl hb hc ha hbc hub huc (vertices_mono hx hux)).elim hab hac
  obtain ⟨Y, hy, ey, huy⟩ := (h.circuit hb).arc_through hv hw hub
  obtain ⟨Q, hQ, hxy, hkeep, _, _⟩ := h.switch_arcs ha hb hab hne hx hy ex ey
  have hxc : X ∪ Y ≠ C := by
    intro heq
    obtain ⟨e, he⟩ := ex.nonempty hne
    exact disjoint_left.mp (h.separate ha hc hac) (hx he) (heq ▸ mem_union_left Y he)
  have hk := hQ.contacts_le_two hl hxy (hkeep hc hac.symm hbc.symm) hxc
  have hsub : insert u (vertices g X ∩ vertices g C) ⊆ vertices g (X ∪ Y) ∩ vertices g C :=
    insert_subset (mem_inter.mpr ⟨vertices_mono subset_union_right huy, huc⟩)
      (inter_subset_inter (vertices_mono subset_union_left) (Subset.refl _))
  have hs := (card_le_card hsub).trans hk
  rw [card_insert_of_not_mem (fun hm => hux (mem_inter.mp hm).1)] at hs
  omega

theorem Maximum.other_arc_meets (h : Maximum g P)
    (hq : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A ∈ P) (hb : B ∈ P) (hc : C ∈ P) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hbc' : (vertices g B ∩ vertices g C).Nonempty)
    (hac' : 2 ≤ (vertices g A ∩ vertices g C).card)
    {X : Finset E} (hx : X ⊆ A) (ex : Ends g X v w) (hne : v ≠ w)
    (hv : v ∈ vertices g B) (hw : w ∈ vertices g B) :
    (vertices g X ∩ vertices g C).Nonempty := by
  have hk := h.arc_contacts hq hl ha hb hc hab hac hbc hbc' sdiff_subset
    (ex.rest hx (h.even ha)) hne hv hw
  by_contra h0
  have heq : vertices g A ∩ vertices g C = vertices g (A \ X) ∩ vertices g C := by
    conv_lhs => left; rw [← union_sdiff_of_subset hx, vertices_union]
    rw [union_inter_distrib_right, not_nonempty_iff_eq_empty.mp h0, empty_union]
  rw [heq] at hac'
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem edge_ends (g : E → V × V) (e : E) : Ends g {e} (g e).1 (g e).2 :=
  fun _ => sum_singleton _ _

theorem Maximum.edge_contacts (h : Maximum g P) (hq : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : A ∈ P) (hb : B ∈ P) (hc : C ∈ P)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hbc' : (vertices g B ∩ vertices g C).Nonempty)
    {e : E} (he : e ∈ A) (hv : (g e).1 ∈ vertices g B) (hw : (g e).2 ∈ vertices g B) :
    (vertices g A ∩ vertices g C).card ≤ 1 := by
  have hp := h.arc_contacts hq hl ha hb hc hab hac hbc hbc' sdiff_subset
    ((edge_ends g e).rest (singleton_subset_iff.mpr he) (h.even ha)) (hl e) hv hw
  rwa [(h.circuit ha).erase_edge hl e] at hp

/-- If three cycles meet a fourth, one cannot contain a contact pair edge
for each of the other two. -/
theorem Maximum.no_two_edges (h : Maximum g P) (hq : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) {D : Finset E}
    (ha : A ∈ P) (hb : B ∈ P) (hc : C ∈ P) (hd : D ∈ P)
    (hab : A ≠ B) (hac : A ≠ C) (had : A ≠ D)
    (hbc : B ≠ C) (hbd : B ≠ D) (hcd : C ≠ D)
    (had' : (vertices g A ∩ vertices g D).Nonempty)
    (hbd' : (vertices g B ∩ vertices g D).Nonempty)
    (hcd' : (vertices g C ∩ vertices g D).Nonempty)
    {e f : E} (he : e ∈ A) (hf : f ∈ A) (hef : e ≠ f)
    (hev : (g e).1 ∈ vertices g B) (hew : (g e).2 ∈ vertices g B)
    (hfv : (g f).1 ∈ vertices g C) (hfw : (g f).2 ∈ vertices g C) : False := by
  obtain ⟨u, hu⟩ := had'
  obtain ⟨v, hv⟩ := hbd'
  obtain ⟨hua, hud⟩ := mem_inter.mp hu
  obtain ⟨hvb, hvd⟩ := mem_inter.mp hv
  have huv : u ≠ v := by
    rintro rfl
    exact (h.only_two hq hl ha hb hd hab hua hvb hud).elim had.symm hbd.symm
  obtain ⟨Y, hy, ey, hvy⟩ := (h.circuit hb).arc_through hev hew hvb
  have he' := (edge_ends g e).rest (singleton_subset_iff.mpr he) (h.even ha)
  obtain ⟨Q, hQ, ha', hkeep, _, _⟩ := h.switch_arcs ha hb hab (hl e) sdiff_subset hy he' ey
  have hQf : f ∈ (A \ {e}) ∪ Y := mem_union_left _
    (mem_sdiff.mpr ⟨hf, by simpa using hef.symm⟩)
  have ha'c : A \ {e} ∪ Y ≠ C := fun h' =>
    disjoint_left.mp (h.separate ha hc hac) hf (h' ▸ hQf)
  have ha'd : A \ {e} ∪ Y ≠ D := fun h' =>
    disjoint_left.mp (h.separate ha hd had) hf (h' ▸ hQf)
  have hk := hQ.edge_contacts hq hl ha' (hkeep hc hac.symm hbc.symm)
    (hkeep hd had.symm hbd.symm) ha'c ha'd hcd hcd' hQf hfv hfw
  rw [vertices_union, (h.circuit ha).erase_edge hl] at hk
  exact huv (card_le_one.mp hk u (mem_inter.mpr ⟨mem_union_left _ hua, hud⟩)
    v (mem_inter.mpr ⟨mem_union_right _ hvy, hvd⟩))

#print axioms Maximum.no_two_edges

end CycleMidpoint
