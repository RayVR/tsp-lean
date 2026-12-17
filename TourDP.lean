import ArcTables

namespace TourDecomposition
open Finset TreeBalance TSPRealTours SelectedCutTours

variable {V : Type*} [DecidableEq V]
local notation "Graph" => Finset (V × V)
local notation "Pools" => Finset V → Finset (Finset V × Finset V)
variable {G H J T : Finset (V × V)}

private theorem disjoint_images (f : V × V → V) (hi : Set.InjOn f (↑T : Set (V × V)))
    (hG : G ⊆ T) (hH : H ⊆ T) (hd : Disjoint G H) :
    Disjoint (G.image f) (H.image f) := by
  apply disjoint_left.mpr
  intro v h₁ h₂
  obtain ⟨e,he,rfl⟩ := mem_image.mp h₁
  obtain ⟨q,hq,heq⟩ := mem_image.mp h₂
  exact disjoint_left.mp hd he (hi (hH hq) (hG he) heq ▸ hq)

theorem separate_owned (hT : partialCover T) (f : V × V → V)
    {C D : Finset V} (hd : Disjoint C D) : separate (owned f C T) (owned f D T) :=
  ⟨disjoint_images _ hT.1 (filter_subset _ _) (filter_subset _ _) (owned_disjoint f hd T),
   disjoint_images _ hT.2 (filter_subset _ _) (filter_subset _ _) (owned_disjoint f hd T)⟩

theorem separate.replace (hs : separate G H) (h₁ : sources J = sources G)
    (h₂ : targets J = targets G) : separate J H := by
  unfold separate
  rw [h₁,h₂]
  exact hs

/-- The children contribute disjoint sources and disjoint targets. -/
def joinRaw (L R : Finset Graph) : Finset Graph :=
  ((L ×ˢ R).filter fun p => Disjoint (sources p.1) (sources p.2) ∧
    Disjoint (targets p.1) (targets p.2)).image fun p => p.1 ∪ p.2

theorem joinRaw_card (L R : Finset Graph) :
    (joinRaw L R).card ≤ L.card * R.card := by
  unfold joinRaw
  exact card_image_le.trans (card_filter_le _ _ |>.trans (card_product _ _).le)

theorem mem_joinRaw {L R : Finset Graph} (hG : G ∈ L) (hH : H ∈ R)
    (hs : separate G H) : G ∪ H ∈ joinRaw L R :=
  mem_image.mpr ⟨(G,H),mem_filter.mpr ⟨mem_product.mpr ⟨hG,hH⟩,hs⟩,rfl⟩

variable [Fintype V]

/-- At most one arc enters a leaf. At most one arc leaves it. -/
def leafRaw (v : V) : Finset Graph :=
  let I := insert (∅ : Graph) (univ.image fun u => {(u,v)})
  let O := insert (∅ : Graph) (univ.image fun u => {(v,u)})
  (I ×ˢ O).image fun p => p.1 ∪ p.2

theorem leafRaw_card (v : V) : (leafRaw v).card ≤ (Fintype.card V + 1)^2 := by
  unfold leafRaw
  refine card_image_le.trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans card_univ.le) _))
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans card_univ.le) _))

private theorem one_end (f : V × V → V) (g : V → V × V) (hi : Set.InjOn f (↑G : Set (V × V)))
    (v : V) (hs : ∀ e : V × V, f e = v → ∃ u, g u = e) :
    G.filter (fun e => f e = v) ∈ insert (∅ : Graph) (univ.image fun u => {g u}) := by
  let F := G.filter fun e => f e = v
  by_cases h : F.Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨hG,hf⟩ := mem_filter.mp he
    obtain ⟨u,hu⟩ := hs e hf
    have hF : F = {e} := eq_singleton_iff_unique_mem.mpr ⟨he,fun a ha =>
      hi (mem_filter.mp ha).1 hG ((mem_filter.mp ha).2.trans hf.symm)⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨u,mem_univ _,by rw [hu]; exact hF.symm⟩)
  · exact mem_insert.mpr (Or.inl (not_nonempty_iff_eq_empty.mp h))

theorem mem_leafRaw (v : V) (hv : partialCover G) (ht : ∀ e ∈ G, e.1 = v ∨ e.2 = v) :
    G ∈ leafRaw v := by
  have hi := one_end Prod.snd (fun u => (u,v)) hv.2 v (fun e h => ⟨e.1,Prod.ext rfl h.symm⟩)
  have ho := one_end Prod.fst (fun u => (v,u)) hv.1 v (fun e h => ⟨e.2,Prod.ext h.symm rfl⟩)
  refine mem_image.mpr ⟨(G.filter fun e => e.2 = v,G.filter fun e => e.1 = v),
    mem_product.mpr ⟨hi,ho⟩,?_⟩
  ext e
  simp only [mem_union,mem_filter]
  specialize ht e
  tauto

/-- At a node, compare the unions of compatible child solutions.
Retain one cheapest witness for each boundary state. -/
noncomputable def table (c : V → V → ℝ) (r : V) (A : Pools) : BinTree V → Finset Graph
  | .leaf v => retain c r {v} (A {v}) (leafRaw v)
  | .node l t => retain c r (l.leaves ∪ t.leaves) (A (l.leaves ∪ t.leaves))
      (joinRaw (table c r A l) (table c r A t))

theorem table_valid {c : V → V → ℝ} {r : V} {A : Pools} {t : BinTree V}
    (hg : G ∈ table c r A t) : partialCover G := by
  cases t <;> rw [table] at hg <;> exact (retain_spec hg).2.1

theorem table_card (c : V → V → ℝ) (r : V) (A : Pools) (t : BinTree V) (w : ℕ)
    (hw : ∀ p ∈ A t.leaves, p.1.card ≤ w ∧ p.2.card ≤ w) :
    (table c r A t).card ≤ (A t.leaves).card * (2*w+1)^(2*w+1) := by
  cases t <;> rw [table] <;> exact retain_card c r _ _ _ w hw

/-- Each feasible tour restriction has a table entry that costs at most as much.
The entry keeps all degrees and connectivity with the exterior. -/
theorem table_complete (c : V → V → ℝ) (r : V) (A : Pools) (hT : partialCover T)
    (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2) (t : BinTree V)
    (hd : t.DisjointSubtrees) (hp : ∀ C ∈ t.subtrees, ports C (owned f C T) ∈ A C)
    (H : Graph) (hs : separate (owned f t.leaves T) H)
    (hc : connected (owned f t.leaves T ∪ H)) :
    ∃ J ∈ table c r A t, sources J = sources (owned f t.leaves T) ∧
      targets J = targets (owned f t.leaves T) ∧
      price c J ≤ price c (owned f t.leaves T) ∧ connected (J ∪ H) := by
  induction t generalizing H with
  | leaf v =>
    have hv : partialCover (owned f {v} T) := hT.mono (filter_subset _ _)
    have hm : owned f {v} T ∈ leafRaw v := mem_leafRaw v hv fun e he => by
      simpa only [mem_singleton] using owned_touches f hf {v} T he
    rw [table,BinTree.leaves]
    exact retain_complete c r _ _ _ hm hv (hp _ (mem_singleton_self _)) hs hc
  | node l t ihl iht =>
    obtain ⟨hdis,hl,ht⟩ := hd
    rw [BinTree.subtrees] at hp
    rw [BinTree.leaves,owned_union] at hs hc ⊢
    let L := owned f l.leaves T
    let R := owned f t.leaves T
    have hLR : separate L R := separate_owned hT f hdis
    obtain ⟨hhL,hhR⟩ := separate_union.mp hs.symm
    obtain ⟨X,hX,hsX,htX,hx,hcx⟩ := ihl hl
      (fun C h => hp C (mem_insert_of_mem (mem_union_left _ h))) (R ∪ H)
      (separate_union.mpr ⟨hLR,hhL.symm⟩) (by rw [← union_assoc]; exact hc)
    have hxR : separate X R := hLR.replace hsX htX
    have hxH : separate X H := hhL.symm.replace hsX htX
    obtain ⟨Y,hY,hsY,htY,hy,hcy⟩ := iht ht
      (fun C h => hp C (mem_insert_of_mem (mem_union_right _ h))) (X ∪ H)
      (separate_union.mpr ⟨hxR.symm,hhR.symm⟩) (by rw [union_left_comm]; exact hcx)
    have hxy : separate X Y := (hxR.symm.replace hsY htY).symm
    have hyH : separate Y H := hhR.symm.replace hsY htY
    have hsc : separate (X ∪ Y) H := (separate_union.mpr ⟨hxH.symm,hyH.symm⟩).symm
    have hcc : connected (X ∪ Y ∪ H) := by rw [union_assoc,union_left_comm]; exact hcy
    have hsu : sources (X ∪ Y) = sources (L ∪ R) := by
      rw [sources_union,sources_union,hsX,hsY]
    have htu : targets (X ∪ Y) = targets (L ∪ R) := by
      rw [targets_union,targets_union,htX,htY]
    have hpu : ports (l.leaves ∪ t.leaves) (X ∪ Y) ∈ A (l.leaves ∪ t.leaves) := by
      have h := hp _ (mem_insert_self _ _)
      rw [owned_union] at h
      unfold ports
      rw [hsu,htu]
      exact h
    have hpr : price c (X ∪ Y) ≤ price c (L ∪ R) := by
      rw [price_union _ hxy,price_union _ hLR]
      exact add_le_add hx hy
    obtain ⟨Z,hZ,hz₁,hz₂,hz,hcz⟩ := retain_complete c r _ _ _ (mem_joinRaw hX hY hxy)
      ((table_valid hX).join (table_valid hY) hxy) hpu hsc hcc
    rw [table]
    exact ⟨Z,hZ,hz₁.trans hsu,hz₂.trans htu,hz.trans hpr,hcz⟩

theorem tour_cover {r : V} {l : List V} (ht : IsTour r l) :
    let G := (arcs r l r).toFinset
    partialCover G ∧ sources G = univ ∧ targets G = univ ∧ connected G := by
  obtain ⟨σ,hs,hc,_⟩ := exists_perm_of_isTour r l ht
  have he (u : V) : (u,σ u) ∈ (arcs r l r).toFinset :=
    List.mem_toFinset.mpr ((hs _ _).mpr rfl)
  refine ⟨⟨?_,?_⟩,eq_univ_of_forall fun x => src_mem (he x),
    eq_univ_of_forall fun x => ?_,?_⟩
  · exact fun _ h₁ _ h₂ => List.inj_on_of_nodup_map (arcs_nodup ht).1
      (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂)
  · exact fun _ h₁ _ h₂ => List.inj_on_of_nodup_map (arcs_nodup ht).2
      (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂)
  · simpa using tgt_mem (he (σ.symm x))
  · exact fun s h => hc s (fun x => (h _ (he x)).symm)

/-- Only connected covers of all vertices qualify at the root. -/
noncomputable def solutions (c : V → V → ℝ) (r : V) (A : Pools) (t : BinTree V) :
    Finset Graph := by
  classical
  exact (table c r A t).filter fun G =>
    sources G = univ ∧ targets G = univ ∧ connected G

theorem solutions_sound {c : V → V → ℝ} {r : V} {A : Pools} {t : BinTree V}
    (hG : G ∈ solutions c r A t) :
    ∃ l : List V, IsTour r l ∧ (arcs r l r).toFinset = G ∧ price c G = pathCost c r l r := by
  classical
  obtain ⟨hg,h₁,h₂,hc⟩ := mem_filter.mp hG
  obtain ⟨hi,hj⟩ := table_valid hg
  obtain ⟨l,ht,rfl⟩ := exists_isTour_of_arcFinset G hi hj h₁ h₂ hc r
  exact ⟨l,ht,rfl,sum_arcs_eq_pathCost c r l ht⟩

/-- One admissible tour suffices to bound the best solution at the root. -/
theorem solutions_complete (c : V → V → ℝ) (r : V) (A : Pools)
    (t : BinTree V) (hd : t.DisjointSubtrees) (hu : t.leaves = univ)
    (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    {l : List V} (ht : IsTour r l)
    (hp : ∀ C ∈ t.subtrees, ports C (owned f C (arcs r l r).toFinset) ∈ A C) :
    ∃ J ∈ solutions c r A t, price c J ≤ pathCost c r l r := by
  classical
  obtain ⟨hv,hs,he,hc⟩ := tour_cover ht
  have hm := table_complete c r A hv f hf t hd hp ∅
  rw [hu,owned_univ,union_empty] at hm
  obtain ⟨J,hj,h₁,h₂,h₃,h₄⟩ := hm (by simp [separate,sources,targets]) hc
  rw [union_empty] at h₄
  exact ⟨J,mem_filter.mpr ⟨hj,h₁.trans hs,h₂.trans he,h₄⟩,
    h₃.trans (sum_arcs_eq_pathCost c r l ht).le⟩

/-- Each cheapest root solution represents a globally optimal tour. -/
theorem solutions_exact (c : V → V → ℝ) (r : V) (A : Pools)
    (t : BinTree V) (hd : t.DisjointSubtrees) (hu : t.leaves = univ)
    (f : V × V → V) (hf : ∀ e, f e = e.1 ∨ f e = e.2)
    {l : List V} (ht : IsTour r l)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r)
    (hp : ∀ C ∈ t.subtrees, ports C (owned f C (arcs r l r).toFinset) ∈ A C) :
    (solutions c r A t).Nonempty ∧
    ∀ G ∈ solutions c r A t, (∀ J ∈ solutions c r A t, price c G ≤ price c J) →
      ∃ s, IsTour r s ∧ (arcs r s r).toFinset = G ∧
        ∀ s', IsTour r s' → pathCost c r s r ≤ pathCost c r s' r := by
  obtain ⟨J,hj,hc⟩ := solutions_complete c r A t hd hu f hf ht hp
  refine ⟨⟨J,hj⟩,fun G hg hm => ?_⟩
  obtain ⟨s,hs,he,hp'⟩ := solutions_sound hg
  exact ⟨s,hs,he,fun s' hs' => hp'.symm.le.trans ((hm J hj).trans (hc.trans (ho s' hs')))⟩

#print axioms solutions_exact
#print axioms table_complete
#print axioms table_card

end TourDecomposition
