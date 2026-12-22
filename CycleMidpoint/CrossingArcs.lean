import CycleMidpoint.Minority

/-!
# Labels after an exchange of two arcs
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {r x y : V} {a b z : ↥P} {U : Finset V} {X Y : Finset E}

theorem Selected.remote (p : Selected g r a b v) (hza : z ≠ a) :
    ∃ t ∈ vertices g a.val, t ≠ v ∧ t ∉ vertices g z.val := by
  have c := p.best.circuit a.prop
  have sz := c.card p.loopless
  have hn := two_vertices p.loopless c.ne
  have hodd := p.ao
  have hm := p.best.contacts_le_two p.loopless a.prop z.prop (val_ne hza.symm)
  have hlt : (vertices g a.val ∩ vertices g z.val).card + 1 < (vertices g a.val).card := by
    by_cases h : a.val.card = 3
    · have := p.best.triangle_contacts p.long a.prop z.prop (val_ne hza.symm) h p.ar
      omega
    · omega
  have hh := card_insert_le v (vertices g a.val ∩ vertices g z.val)
  obtain ⟨t,ht,he⟩ := exists_mem_not_mem_of_card_lt_card (lt_of_le_of_lt hh hlt)
  exact ⟨t,ht, fun hv => he (mem_insert.mpr (.inl hv)), fun hz =>
    he (mem_insert_of_mem (mem_inter.mpr ⟨ht,hz⟩))⟩

/-- Two contacts on the first cycle and a second cycle that stays fixed. -/
structure Exchange (g : E → V × V) (r : V) {P : Finset (Finset E)}
    (a b z : ↥P) (v x y : V) (U : Finset V) : Prop extends Selected g r a b v where
  za : z ≠ a
  zb : z ≠ b
  xy : x ≠ y
  xc : x ∈ vertices g a.val ∩ U ∩ vertices g z.val
  yc : y ∈ vertices g a.val ∩ U ∩ vertices g z.val
  off : border g U \ (a.val ∪ b.val) ⊆ z.val
  contacts : ∀ w ∈ U, w ∈ vertices g a.val ∪ vertices g b.val → w ≠ v → w ∈ vertices g z.val
  bridge : 2 ≤ (vertices g z.val ∩ vertices g b.val).card ∨ a.val ∩ inside g U ⊆ star g v


theorem Exchange.both (p : Exchange g r a b z v x y U) :
    vertices g a.val ∩ vertices g z.val = {x,y} := by
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · intro u hu
    have alone (t) (ht : t ∈ vertices g a.val ∩ U ∩ vertices g z.val) :
        t ∈ vertices g a.val ∩ vertices g z.val :=
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht).1).1,(mem_inter.mp ht).2⟩
    rcases mem_insert.mp hu with he|he
    · exact he.symm ▸ alone x p.xc
    · exact (mem_singleton.mp he).symm ▸ alone y p.yc
  · rw [card_pair p.xy]
    exact p.best.contacts_le_two p.loopless a.prop z.prop (val_ne p.za.symm)

theorem Exchange.mobile (p : Exchange g r a b z v x y U)
    (f : V → Bool) (hf : ∀ e ∉ a.val ∪ z.val, f (g e).1 = f (g e).2)
    {t : V} (ht : t ∈ vertices g a.val ∪ vertices g b.val) (htx : t ≠ x) (hty : t ≠ y) :
    f t = f v := by
  have hb (u) (hu : u ∈ vertices g b.val) : f u = f v := by
    apply (p.best.circuit b.prop).constant f _ hu p.right
    exact fun _ he => hf _ fun h =>
      (mem_union.mp h).elim
        (disjoint_left.mp (p.best.separate b.prop a.prop (val_ne p.ne.symm)) he)
        (disjoint_left.mp (p.best.separate b.prop z.prop (val_ne p.zb.symm)) he)
  rcases mem_union.mp ht with ha|hc
  · by_cases hv : t = v
    · rw [hv]
    have hz : t ∉ vertices g z.val := fun h => by
      have hr := mem_inter.mpr ⟨ha,h⟩
      rw [p.both] at hr
      simp [htx,hty] at hr
    obtain ⟨u,hu,huv,huz⟩ := p.reverse.remote p.zb
    refine Eq.trans ?_ (hb u hu)
    have hmeet : meet g P a z := ⟨p.za.symm, x, by rw [p.both]; simp⟩
    exact p.labels_agree p.za p.zb f
      (fun _ he hn => hf _ (not_or.mpr ⟨fun h => he (mem_union_left _ h),hn⟩ ∘ mem_union.mp))
      (.inl (.inl hmeet)) (mem_union_left _ ha) hv hz (mem_union_right _ hu) huv huz
  · exact hb t hc


/-- Each new circuit retains a vertex of the selected pair distinct from the two contacts. -/
theorem Exchange.third (p : Exchange g r a b z v x y U)
    (hx : X ⊆ a.val) (hy : Y ⊆ z.val) (ex : Ends g X x y) (ey : Ends g Y x y) :
    ∃ w ∈ vertices g (X ∪ Y), w ∈ vertices g a.val ∪ vertices g b.val ∧ w ≠ x ∧ w ≠ y := by
  have hn : v ∉ vertices g z.val := p.no_third p.za p.zb
  have hnx : v ≠ x := fun h => hn (h.symm ▸ (mem_inter.mp p.xc).2)
  have hny : v ≠ y := fun h => hn (h.symm ▸ (mem_inter.mp p.yc).2)
  rcases p.bridge with hi|hi
  · have hh := p.best.other_arc_meets p.quartic p.loopless z.prop a.prop b.prop
      (val_ne p.za) (val_ne p.zb) (val_ne p.ne)
      ⟨v,mem_inter.mpr ⟨p.left,p.right⟩⟩ hi hy ey p.xy
      (ex.first p.xy p.loopless |> vertices_mono hx)
      (ex.symm.first p.xy.symm p.loopless |> vertices_mono hx)
    obtain ⟨w,hw⟩ := hh
    obtain ⟨hwy,hwb⟩ := mem_inter.mp hw
    refine ⟨w, vertices_mono subset_union_right hwy, mem_union_right _ hwb, ?_, ?_⟩
    · intro he
      exact hnx (p.unique (he.symm ▸ vertices_mono hx (ex.first p.xy p.loopless)) hwb
        |>.symm.trans he)
    · intro he
      exact hny (p.unique (he.symm ▸ vertices_mono hx (ex.symm.first p.xy.symm p.loopless)) hwb
        |>.symm.trans he)
  · have hsu : ¬vertices g X ⊆ ({x,y} : Finset V) := by
      intro hs
      have hu : vertices g X ⊆ U := hs.trans (by
        simpa only [insert_subset_iff, singleton_subset_iff] using
          And.intro (mem_inter.mp (mem_inter.mp p.xc).1).2 (mem_inter.mp (mem_inter.mp p.yc).1).2)
      obtain ⟨e,he⟩ := ex.nonempty p.xy
      have hv := hi (mem_inter.mpr ⟨hx he,
        mem_inside.mpr ⟨hu (ends_mem he).1, hu (ends_mem he).2⟩⟩)
      have hc := hs ((vertex_iff p.loopless).mpr ⟨e,mem_inter.mpr ⟨he,hv⟩⟩)
      simp [hnx,hny] at hc
    obtain ⟨w,hw,hne⟩ := not_subset.mp hsu
    simp only [mem_insert, mem_singleton, not_or] at hne
    exact ⟨w, vertices_mono subset_union_left hw, mem_union_left _ (vertices_mono hx hw), hne⟩


/-- A hidden vertex gives a label off the split cycle. -/
theorem Exchange.hidden_flat (p : Exchange g r a b z v x y U)
    (e : E) (he : e ∉ z.val) :
    let Z := U \ (vertices g a.val ∪ vertices g b.val)
    decide ((g e).1 ∈ Z) = decide ((g e).2 ∈ Z) := by
  let R := vertices g a.val ∪ vertices g b.val
  by_cases h : e ∈ a.val ∪ b.val
  · have hh := ends_mem (g := g) h
    rw [vertices_union] at hh
    simp [hh.1, hh.2]
  have hsame : (g e).1 ∈ U ↔ (g e).2 ∈ U :=
    by_contra fun hbad => he (p.off (mem_sdiff.mpr ⟨mem_border.mpr hbad,h⟩))
  have hn (t : V) (ht : t ∈ U) (hes : e ∈ star g t) : t ∉ R := by
    intro hm
    have ht' : t ≠ v := fun ht' => h (p.best.full_star p.quartic p.loopless
      a.prop b.prop (val_ne p.ne) p.left p.right (ht' ▸ hes))
    have hz := p.contacts t ht hm ht'
    rcases mem_union.mp hm with ha|hb
    · exact (mem_union.mp (p.best.full_star p.quartic p.loopless a.prop z.prop
        (val_ne p.za.symm) ha hz hes)).elim (fun hh => h (mem_union_left _ hh)) he
    · exact (mem_union.mp (p.best.full_star p.quartic p.loopless b.prop z.prop
        (val_ne p.zb.symm) hb hz hes)).elim (fun hh => h (mem_union_right _ hh)) he
  dsimp only
  apply decide_eq_decide.mpr
  simp only [mem_sdiff]
  exact ⟨fun hg => ⟨hsame.mp hg.1, hn _ (hsame.mp hg.1) ((star_iff p.loopless).mpr (.inr rfl))⟩,
    fun hg => ⟨hsame.mpr hg.1, hn _ (hsame.mpr hg.1) ((star_iff p.loopless).mpr (.inl rfl))⟩⟩

end CycleMidpoint
