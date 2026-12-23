import MarkedAtoms

/-!
# Groups of incident edges from depth-first search

Start at a vertex r. Make a group of all edges from r to each component of the rest.
Select one of these edges to enter the component. Continue from its other end.
A selection of one edge from each group connects the graph.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {U A B : Finset V} {r : V}

/-- A group has a center and one edge of the search tree. -/
structure SearchGroup (V E : Type) where
  center : V
  link : E
  edges : Finset E
  deriving DecidableEq

/-- One edge from each group connects the active vertices to the first vertex.
The groups can omit edges of the graph. -/
structure SpanningGroups (g : E → V × V) (r : V) (U : Finset V)
    (L : Finset (SearchGroup V E)) : Prop where
  size : L.card = U.card
  incident : ∀ c ∈ L, c.link ∈ c.edges ∧ c.edges ⊆ star g c.center
  blocks : (L : Set (SearchGroup V E)).PairwiseDisjoint SearchGroup.edges
  parent : ∀ x ∈ U, ∃ c ∈ L, c.center ≠ x ∧ c.link ∈ star g x
  connect : ∀ f : V → Bool, (∀ c ∈ L, ∃ e ∈ c.edges, f (g e).1 = f (g e).2) →
    ∀ x ∈ U, f r = f x

/-- A search of the full induced graph also partitions its edges. -/
structure SearchGroups (g : E → V × V) (r : V) (U : Finset V)
    (L : Finset (SearchGroup V E)) : Prop extends SpanningGroups g r U L where
  cover : L.biUnion SearchGroup.edges = inside g (insert r U)
  above : ∀ c ∈ L, ∀ f : V → Bool,
    (∀ e ∈ inside g (insert r U) \ c.edges, f (g e).1 = f (g e).2) → f r = f c.center

variable {J K L : Finset (SearchGroup V E)}

theorem SearchGroups.sub (h : SearchGroups g r U L) {c : SearchGroup V E} (hc : c ∈ L) :
    c.edges ⊆ inside g (insert r U) := by
  rw [← h.cover]
  exact subset_biUnion_of_mem SearchGroup.edges hc

omit [DecidableEq E] in
private theorem cut_subset (h : A ⊆ B) : inside g A ⊆ inside g B :=
  fun _ he => mem_inside.mpr ⟨h (mem_inside.mp he).1,h (mem_inside.mp he).2⟩

theorem add_search_side
    (hAB : Disjoint A B)
    (ht : inside g (insert r (A ∪ B)) = inside g (insert r A) ∪ inside g (insert r B))
    (hd : Disjoint (inside g (insert r A)) (inside g (insert r B)))
    (ha : SearchGroups g r A J) (hb : SearchGroups g r B K) :
    SearchGroups g r (A ∪ B) (J ∪ K) := by
  have hd' (c) (hc : c ∈ J) (b) (h : b ∈ K) : Disjoint c.edges b.edges :=
    hd.mono (ha.sub hc) (hb.sub h)
  have hdL : Disjoint J K := by
    rw [disjoint_left]
    exact fun c hc h => disjoint_left.mp (hd' c hc c h) (ha.incident _ hc).1 (hb.incident _ h).1
  refine ⟨⟨by rw [card_union_of_disjoint hdL,card_union_of_disjoint hAB,ha.size,hb.size],
    fun c hc => (mem_union.mp hc).elim (ha.incident _) (hb.incident _),?_,?_,?_⟩,
    by
      rw [ht,← ha.cover,← hb.cover]
      ext
      simp only [mem_biUnion,mem_union,or_and_right,exists_or],?_⟩
  · intro c hc b he hne
    rcases mem_union.mp hc with hc|hc <;> rcases mem_union.mp he with he|he
    · exact ha.blocks hc he hne
    · exact hd' c hc b he
    · exact (hd' b he c hc).symm
    · exact hb.blocks hc he hne
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨c,hc,p⟩ := ha.parent x h
      exact ⟨c,mem_union_left _ hc,p⟩
    obtain ⟨c,hc,p⟩ := hb.parent x h
    exact ⟨c,mem_union_right _ hc,p⟩
  · intro f hf x hx
    rcases mem_union.mp hx with h|h
    · exact ha.connect f (fun c hc => hf c (mem_union_left _ hc)) x h
    exact hb.connect f (fun c hc => hf c (mem_union_right _ hc)) x h
  · intro c hc f hf
    rw [ht] at hf
    rcases mem_union.mp hc with h|h
    · exact ha.above c h f (fun e he => hf e (mem_sdiff.mpr
        ⟨mem_union_left _ (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩))
    exact hb.above c h f (fun e he => hf e (mem_sdiff.mpr
      ⟨mem_union_right _ (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩))

theorem to_side (hs : A ⊆ U) (ht : ∀ e ∈ inside g U, (g e).1 ∈ A ↔ (g e).2 ∈ A)
    (hj : Joins g univ (insert r U)) : Joins g univ (insert r A) := by
  intro u hu v hv f hf
  let b (x) := if x ∈ insert r A then f x else f r
  have he : ∀ e ∈ univ ∩ inside g (insert r U), b (g e).1 = b (g e).2 := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).2
    have hh : (g e).1 ∈ insert r A → (g e).2 ∈ insert r A → f (g e).1 = f (g e).2 :=
      fun i j => hf e (mem_inter.mpr ⟨mem_univ _, mem_inside.mpr ⟨i,j⟩⟩)
    by_cases i : (g e).1 ∈ insert r A <;> by_cases j : (g e).2 ∈ insert r A
    · simp only [b,if_pos i,if_pos j,hh i j]
    · have h : (g e).1 = r := by
        rcases mem_insert.mp i with h|h
        · exact h
        exact (j (mem_insert_of_mem ((ht e (mem_inside.mpr
          ⟨hs h,(mem_insert.mp h₂).resolve_left fun h => j (mem_insert.mpr (Or.inl h))⟩)).mp h))).elim
      simp only [b,if_pos i,if_neg j,h,ite_self]
    · have h : (g e).2 = r := by
        rcases mem_insert.mp j with h|h
        · exact h
        exact (i (mem_insert_of_mem ((ht e (mem_inside.mpr
          ⟨(mem_insert.mp h₁).resolve_left fun h => i (mem_insert.mpr (Or.inl h)),hs h⟩)).mpr h))).elim
      simp only [b,if_neg i,if_pos j,h,ite_self]
    simp only [b,if_neg i,if_neg j]
  simpa only [b,if_pos hu,if_pos hv] using hj u (insert_subset_insert r hs hu)
    v (insert_subset_insert r hs hv) b he

theorem side_edges (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ht : ∀ e ∈ inside g (A ∪ B), (g e).1 ∈ A ↔ (g e).2 ∈ A)
    (hd : Disjoint A B) (r : V) :
    inside g (insert r (A ∪ B)) = inside g (insert r A) ∪ inside g (insert r B) ∧
    Disjoint (inside g (insert r A)) (inside g (insert r B)) := by
  constructor
  · apply Subset.antisymm _ (union_subset
      (cut_subset (insert_subset_insert r subset_union_left))
      (cut_subset (insert_subset_insert r subset_union_right)))
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp he
    rw [mem_union,mem_inside,mem_inside]
    simp only [mem_insert,mem_union] at h₁ h₂ ⊢
    by_cases i : (g e).1 = r
    · tauto
    by_cases j : (g e).2 = r
    · tauto
    have h := ht e (mem_inside.mpr ⟨mem_union.mpr (h₁.resolve_left i),
      mem_union.mpr (h₂.resolve_left j)⟩)
    tauto
  · rw [disjoint_left]
    intro e ha hb
    have hr (i : V) (hi : i ∈ insert r A) (hj : i ∈ insert r B) : i = r := by
      rcases mem_insert.mp hi with h | h
      · exact h
      exact (mem_insert.mp hj).resolve_right (disjoint_left.mp hd h)
    exact hl e ((hr _ (mem_inside.mp ha).1 (mem_inside.mp hb).1).trans
      (hr _ (mem_inside.mp ha).2 (mem_inside.mp hb).2).symm)

omit [DecidableEq E] in
theorem next_vertex {e : E}
    (he : e ∈ inside g (insert r U)) (hu : e ∉ inside g U) (hl : (g e).1 ≠ (g e).2) :
    ∃ x ∈ U, (g e = (r,x) ∨ g e = (x,r)) := by
  rcases h : g e with ⟨a,b⟩
  simp only [mem_inside,h,mem_insert] at he hu
  simp only [h] at hl
  rcases he.1 with ha|ha
  · subst a
    exact ⟨b,he.2.resolve_left (Ne.symm hl),Or.inl rfl⟩
  exact ⟨a,ha,Or.inr (by rw [he.2.resolve_right fun h => hu ⟨ha,h⟩])⟩

theorem add_search_first (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : r ∉ U) {x : V} (hx : x ∈ U) {e : E} (he : g e = (r,x) ∨ g e = (x,r))
    (h : SearchGroups g x (U.erase x) K) :
    SearchGroups g r U (insert ⟨r,e,inside g (insert r U) \ inside g U⟩ K) := by
  let D := inside g (insert r U) \ inside g U
  let c : SearchGroup V E := ⟨r,e,D⟩
  have hrx : r ≠ x := fun eq => hr (eq.symm ▸ hx)
  have hin : e ∈ D := by rcases he with h'|h' <;> simp [D,h',hr,hx]
  have hsub : D ⊆ star g r := by
    intro d hd
    obtain ⟨i,hi,h'|h'⟩ := next_vertex (mem_sdiff.mp hd).1 (mem_sdiff.mp hd).2 (hl d)
    · simp [star,h',show i ≠ r by rintro rfl; contradiction]
    simp [star,h',show i ≠ r by rintro rfl; contradiction]
  have hs : K.biUnion SearchGroup.edges = inside g U := by rw [h.cover,insert_erase hx]
  have hd (b) (hb : b ∈ K) : Disjoint c.edges b.edges := by
    rw [disjoint_left]
    intro i h₁ h₂
    exact (mem_sdiff.mp h₁).2 (hs ▸ (mem_biUnion.mpr ⟨b,hb,h₂⟩ : i ∈ K.biUnion SearchGroup.edges))
  have hout : c ∉ K := fun hc => disjoint_left.mp (hd c hc) hin hin
  change SearchGroups g r U (insert c K)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [card_insert_of_not_mem hout,h.size,card_erase_add_one hx]
  · intro b hb
    rcases mem_insert.mp hb with rfl|h'
    · exact ⟨hin,hsub⟩
    exact h.incident _ h'
  · intro b hb a ha hne
    rcases mem_insert.mp hb with heq|hb <;> rcases mem_insert.mp ha with heq'|ha
    · exact (hne (heq.trans heq'.symm)).elim
    · rw [heq]; exact hd a ha
    · rw [heq']; exact (hd b hb).symm
    exact h.blocks hb ha hne
  · intro i hi
    by_cases hi' : i = x
    · subst i
      refine ⟨c,mem_insert_self _ _,hrx,?_⟩
      change e ∈ star g x
      rcases he with h'|h' <;> simp [star,h',hrx]
    obtain ⟨b,hb,hp⟩ := h.parent i (mem_erase.mpr ⟨hi',hi⟩)
    exact ⟨b,mem_insert_of_mem hb,hp⟩
  · intro f hf i hi
    have const (j) (hj : j ∈ U) : f x = f j := by
      by_cases h' : j = x
      · rw [h']
      exact h.connect f (fun b hb => hf b (mem_insert_of_mem hb)) j (mem_erase.mpr ⟨h',hj⟩)
    obtain ⟨a,ha,hf'⟩ := hf c (mem_insert_self _ _)
    obtain ⟨j,hj,hj'⟩ := next_vertex (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2 (hl a)
    have hfj : f r = f j := by
      rcases hj' with h'|h' <;> rw [h'] at hf'
      · exact hf'
      exact hf'.symm
    exact hfj.trans ((const j hj).symm.trans (const i hi))
  · rw [biUnion_insert,hs]
    exact sdiff_union_of_subset (cut_subset (subset_insert r U))
  · intro b hb f hf
    rcases mem_insert.mp hb with rfl|h'
    · rfl
    have hstep := hf e (mem_sdiff.mpr ⟨(mem_sdiff.mp hin).1,disjoint_left.mp (hd b h') hin⟩)
    have hx' : f r = f x := by
      rcases he with h₁|h₁ <;> rw [h₁] at hstep
      · exact hstep
      exact hstep.symm
    refine hx'.trans (h.above b h' f ?_)
    rw [insert_erase hx]
    exact fun d hd => hf d (mem_sdiff.mpr
      ⟨cut_subset (subset_insert r U) (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩)

/-- A search can select a maximum-priority link in every group. -/
theorem search_priority (hl : ∀ e, (g e).1 ≠ (g e).2) (p : E → ℝ)
    (hr : r ∉ U) (hj : Joins g univ (insert r U)) :
    ∃ L, SearchGroups g r U L ∧
      ∀ c ∈ L, ∀ e ∈ c.edges, p e ≤ p c.link := by
  induction U using Finset.strongInductionOn generalizing r with
  | _ U ih =>
    rcases eq_empty_or_nonempty U with rfl | hU
    · refine ⟨∅, ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, ?_, by simp⟩, by simp⟩
      ext e
      simp only [biUnion_empty, insert_empty_eq, mem_inside, mem_singleton]
      exact iff_of_false (by simp) (fun h => hl e (h.1.trans h.2.symm))
    by_cases h : Joins g univ U
    · have hx : U ⊂ insert r U :=
        ⟨subset_insert _ _, fun hi => hr (hi (mem_insert_self _ _))⟩
      obtain ⟨d, _, hd⟩ := not_disjoint_iff.mp (joins_iff_cut.mp hj U hU hx)
      have hdD : d ∈ inside g (insert r U) \ inside g U := by
        refine mem_sdiff.mpr ⟨(mem_inter.mp hd).1, ?_⟩
        intro hi
        exact (mem_border.mp (mem_inter.mp hd).2)
          ⟨fun _ => (mem_inside.mp hi).2, fun _ => (mem_inside.mp hi).1⟩
      let D := inside g (insert r U) \ inside g U
      obtain ⟨e, heD, hemax⟩ := exists_max_image D p ⟨d, hdD⟩
      obtain ⟨v, hv, hve⟩ := next_vertex (mem_sdiff.mp heD).1
        (mem_sdiff.mp heD).2 (hl e)
      obtain ⟨K, hK, hpK⟩ := ih (U.erase v) (erase_ssubset hv)
        (not_mem_erase v U) (by rwa [insert_erase hv])
      let c : SearchGroup V E := ⟨r, e, D⟩
      refine ⟨insert c K, add_search_first hl hr hv hve hK, ?_⟩
      intro b hb a ha
      rcases mem_insert.mp hb with rfl | hb
      · exact hemax a ha
      exact hpK b hb a ha
    · rw [joins_iff_cut] at h
      push_neg at h
      obtain ⟨A, hA, hAU, ha⟩ := h
      let B := U \ A
      have hu : A ∪ B = U := union_sdiff_of_subset hAU.subset
      have hb : B ⊂ U := by
        refine ⟨sdiff_subset, fun hh => ?_⟩
        obtain ⟨x, hx⟩ := hA
        exact (mem_sdiff.mp (hh (hAU.subset hx))).2 hx
      have he (e) (he : e ∈ inside g U) : (g e).1 ∈ A ↔ (g e).2 ∈ A := by
        exact Classical.byContradiction fun hen =>
          disjoint_left.mp ha (mem_univ e) (mem_inter.mpr ⟨he, mem_border.mpr hen⟩)
      have he' (e) (heU : e ∈ inside g U) : (g e).1 ∈ B ↔ (g e).2 ∈ B := by
        simp only [B, mem_sdiff, (mem_inside.mp heU).1, (mem_inside.mp heU).2, he e heU]
      obtain ⟨J, hJ, hpJ⟩ := ih A hAU (fun h => hr (hAU.subset h))
        (to_side hAU.subset he hj)
      obtain ⟨K, hK, hpK⟩ := ih B hb (fun h => hr (hb.subset h))
        (to_side hb.subset he' hj)
      have hd : Disjoint A B :=
        disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
      obtain ⟨ht, hd'⟩ := side_edges hl (by rwa [hu]) hd r
      refine ⟨J ∪ K, hu ▸ add_search_side hd ht hd' hJ hK, ?_⟩
      intro c hc e hec
      rcases mem_union.mp hc with hc | hc
      · exact hpJ c hc e hec
      exact hpK c hc e hec

#print axioms search_priority

/-- One group for each tree edge. The other edges of the group have the same upper end. -/
theorem search_groups (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hr : r ∉ U) (hj : Joins g univ (insert r U)) :
    ∃ L, SearchGroups g r U L := by
  obtain ⟨L, hL, _⟩ := search_priority hl (fun _ => 0) hr hj
  exact ⟨L, hL⟩

#print axioms search_groups

variable [Fintype V]

omit [Fintype V] in
private theorem Quartic.joins_small_cut (hg : Quartic g) (p : V → Prop) [DecidablePred p]
    (hp : ∀ x, x ∈ U ↔ ¬p x) (hb : boundary g (fun x => decide (p x)) < 8) :
    Joins g univ U := by
  intro u hu v hv f hf
  apply Classical.byContradiction
  intro hne
  let z (b : Bool) (i : V) := if p i then b else f i
  have hc (b) := hg.cuts (z b) ⟨u,v,by simp [z,(hp u).mp hu,(hp v).mp hv,hne]⟩
  have hs : boundary g (z true) + boundary g (z false) = boundary g (fun x => decide (p x)) := by
    rw [boundary,boundary,← sum_add_distrib,boundary]
    apply sum_congr rfl
    intro e _
    by_cases i : p (g e).1 <;> by_cases j : p (g e).2
    · simp [jump,z,i,j]
    · cases h : f (g e).2 <;> simp [jump,z,i,j,h]
    · cases h : f (g e).1 <;> simp [jump,z,i,j,h]
    have h := hf e (by simp [hp,i,j])
    simp [jump,z,i,j,h]
  have := hc true
  have := hc false
  omega

/-- Deletion of a vertex preserves connectivity in a quartic graph with minimum cut four. -/
theorem Quartic.joins_erase (hg : Quartic g) (r : V) : Joins g univ (univ.erase r) := by
  apply hg.joins_small_cut (fun i => i = r) (by simp)
  have he : boundary g (fun i => decide (i = r)) = (star g r).card := by
    simp only [boundary,star,jump,card_filter,ite_not]
  rw [he,hg.degree]
  decide

/-- Deletion of adjacent vertices also preserves connectivity. -/
theorem Quartic.joins_pair (hg : Quartic g) {x : V} (hx : x ≠ r)
    (ht : (star g x ∩ star g r).Nonempty) :
    Joins g univ ((univ.erase r).erase x) := by
  apply hg.joins_small_cut (fun i => i = x ∨ i = r) (by simp)
  have := pair_boundary hg hx
  have := card_pos.mpr ht
  omega

private theorem cut_erase (hl : ∀ e, (g e).1 ≠ (g e).2) (r : V) :
    inside g (insert r (univ.erase r)) \ inside g (univ.erase r) = star g r := by
  ext e
  rw [insert_erase (mem_univ _)]
  by_cases i : (g e).1 = r <;> by_cases j : (g e).2 = r
  · exact absurd (i.trans j.symm) (hl e)
  all_goals simp [star,i,j]

/-- The four edges at the first vertex form one group. -/
theorem full_search (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (r : V) :
    ∃ L, SearchGroups g r (univ.erase r) L ∧
      ∃ c ∈ L, c.center = r ∧ c.edges = star g r := by
  let U := univ.erase r
  have heq := cut_erase hl r
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star g r).card by rw [hg.degree]; decide)
  rw [← heq,mem_sdiff] at he
  obtain ⟨x,hx,h⟩ := next_vertex he.1 he.2 (hl e)
  obtain ⟨K,hK⟩ := search_groups hl (not_mem_erase x U)
    (by rw [insert_erase hx]; exact hg.joins_erase r)
  exact ⟨_,add_search_first hl (not_mem_erase r univ) hx h hK,_,mem_insert_self _ _,rfl,heq⟩

#print axioms full_search

/-- Start the search with the specified edge. The first two groups have sizes four and three. -/
theorem search_with_link (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) {t : E} (ht : t ∈ star g r) :
    ∃ L, SearchGroups g r (univ.erase r) L ∧ (⟨r,t,star g r⟩ : SearchGroup V E) ∈ L ∧
      ∃ c ∈ L, c.center ≠ r ∧ t ∈ star g c.center ∧ c.edges.card = 3 := by
  let U := univ.erase r
  have heq := cut_erase hl r
  have ht' := ht
  rw [← heq,mem_sdiff] at ht'
  obtain ⟨x,hx,h⟩ := next_vertex ht'.1 ht'.2 (hl t)
  have hxr := (mem_erase.mp hx).1
  have hi : t ∈ star g x := by rcases h with h|h <;> simp [star,h,hxr.symm]
  have hj := hg.joins_pair hxr ⟨t,mem_inter.mpr ⟨hi,ht⟩⟩
  let A := inside g (insert x (U.erase x)) \ inside g (U.erase x)
  have hc : A.card = 3 := by
    have hA : A = star g x \ star g r := by
      ext e
      unfold A
      rw [insert_erase hx]
      by_cases i : (g e).1 = x <;> by_cases j : (g e).2 = x
      · exact absurd (i.trans j.symm) (hl e)
      · simp [star,U,i,j,hxr]
      · simp [star,U,i,j,hxr]
      simp [star,U,i,j]
    rw [hA]
    have := card_sdiff_add_card_inter (star g x) (star g r)
    have := h6.simple hg hn x r hxr
    have := card_pos.mpr (show (star g x ∩ star g r).Nonempty from ⟨_,mem_inter.mpr ⟨hi,ht⟩⟩)
    have := hg.degree x
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨v,hv,hve⟩ := next_vertex (mem_sdiff.mp he).1 (mem_sdiff.mp he).2 (hl e)
  obtain ⟨K,hK⟩ := search_groups hl (not_mem_erase v (U.erase x))
    (by rw [insert_erase hv]; exact hj)
  have hL := add_search_first hl (not_mem_erase x U) hv hve hK
  have hF := add_search_first hl (not_mem_erase r univ) hx h hL
  rw [heq] at hF
  exact ⟨_,hF,mem_insert_self _ _,⟨x,e,A⟩,mem_insert_of_mem (mem_insert_self _ _),hxr,hi,hc⟩

#print axioms search_with_link

end
end RailBridge.Paired
