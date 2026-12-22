import CycleMidpoint.Separator

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

/-- Make a simple graph from a symmetric irreflexive relation. -/
def relationGraph (g : V → V → Prop)
    (hsymm : Symmetric g) (hirr : Irreflexive g) : SimpleGraph V where
  Adj := g
  symm _ _ h := hsymm h
  loopless u h := hirr u h

/-- The number of directed adjacent pairs in a finite relation. -/
noncomputable def relationEdgeCount (g : V → V → Prop)
    (_hsymm : Symmetric g) (_hirr : Irreflexive g) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun p : V × V ↦ g p.1 p.2).card

/-- Delete one undirected edge from a relation. -/
def deleteEdge (g : V → V → Prop) (a b : V) (u v : V) : Prop :=
  g u v ∧ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))

section
omit [Fintype V] [DecidableEq V]

lemma deleteEdge_symmetric (hsymm : Symmetric g) (a b : V) :
    Symmetric (deleteEdge g a b) := by
  rintro u v ⟨huv, hne⟩
  refine ⟨hsymm huv, ?_⟩
  intro h
  apply hne
  rcases h with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

lemma deleteEdge_irreflexive (hirr : Irreflexive g) (a b : V) :
    Irreflexive (deleteEdge g a b) := by
  intro u huu
  exact hirr u huu.1

lemma deleteEdge_of_not_endpoints
    {a b u v : V} (hu : u ≠ a ∧ u ≠ b) (hguv : g u v) :
    deleteEdge g a b u v := by
  refine ⟨hguv, ?_⟩
  rintro (h | h)
  · exact hu.1 h.1
  · exact hu.2 h.1

lemma deleteEdge_of_target_not_endpoints
    {a b u v : V} (hv : v ≠ a ∧ v ≠ b) (hguv : g u v) :
    deleteEdge g a b u v := by
  refine ⟨hguv, ?_⟩
  rintro (h | h)
  · exact hv.2 h.2
  · exact hv.1 h.2

private lemma walk_label_eq
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D : Finset V} {f : V → Bool}
    (hf : ∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v)
    {r w : {v : V // v ∉ D}}
    (p : (awayGraph g hsymm hirr D).Walk r w) :
    f r = f w := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
      exact (hf u u.property v v.property huv).trans ih

end

omit [Fintype V] in
private lemma walk_eq_away_singleton
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {a b d : V} {c f : V → Bool}
    (hc : ∀ u ∉ ({a, b} : Finset V),
      ∀ v ∉ ({a, b} : Finset V), g u v → c u = c v)
    (hf : ∀ u ∉ ({d} : Finset V),
      ∀ v ∉ ({d} : Finset V), deleteEdge g a b u v → f u = f v)
    {r w : {v : V // v ∉ ({a, b} : Finset V)}}
    (hrd : c r ≠ c d)
    (p : (awayGraph g hsymm hirr {a, b}).Walk r w) :
    f r = f w := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
      have hcuv : c u = c v := hc u u.property v v.property huv
      have hud : u.1 ≠ d := by
        intro h
        subst d
        exact hrd rfl
      have hvd : v.1 ≠ d := by
        intro h
        subst d
        exact hrd hcuv
      have huends : u.1 ≠ a ∧ u.1 ≠ b := by simpa using u.property
      have hfuv : f u = f v :=
        hf u (by simpa using hud) v (by simpa using hvd)
          (deleteEdge_of_not_endpoints huends huv)
      exact hfuv.trans (ih (hcuv.symm ▸ hrd))

omit [Fintype V] in
/-- Deletion of a separating edge preserves 2-connectivity. -/
theorem twoConnected_deleteEdge_of_separating
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (htwo : TwoConnected g) {a b : V}
    (hfail : ¬ConnectedAway g {a, b}) :
    TwoConnected (deleteEdge g a b) := by
  classical
  obtain ⟨c, hc, r₀, hr₀, r₁, hr₁, hrne⟩ :=
    not_connectedAway_iff.mp hfail
  intro D hDcard f hf u hu v hv
  refine htwo D hDcard f ?_ u hu v hv
  intro x hx y hy hxy
  by_cases hremoved : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · have habD : a ∉ D ∧ b ∉ D := by
      rcases hremoved with h | h
      · exact ⟨h.1 ▸ hx, h.2 ▸ hy⟩
      · exact ⟨h.2 ▸ hy, h.1 ▸ hx⟩
    have habne : a ≠ b := by
      rcases hremoved with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
      · intro hab
        apply hirr a
        simpa [hxa, hyb, hab] using hxy
      · intro hab
        apply hirr a
        simpa [hxb, hya, hab] using hxy
    have hab : f a = f b := by
      rcases D.eq_empty_or_nonempty with hD | ⟨d, hd⟩
      · subst D
        have hfa : f a = f r₀ := by
          have hconn := htwo ({b} : Finset V) (by simp)
          apply hconn f
          · intro p hp q hq hpq
            apply hf p (by simp) q (by simp)
            refine ⟨hpq, ?_⟩
            rintro (h | h)
            · exact hq (by simpa using h.2)
            · exact hp (by simpa using h.1)
          · simpa using habne
          · intro h
            apply hr₀
            exact Finset.mem_insert_of_mem h
        have hfb : f b = f r₀ := by
          have hconn := htwo ({a} : Finset V) (by simp)
          apply hconn f
          · intro p hp q hq hpq
            apply hf p (by simp) q (by simp)
            refine ⟨hpq, ?_⟩
            rintro (h | h)
            · exact hp (by simpa using h.1)
            · exact hq (by simpa using h.2)
          · simpa using habne.symm
          · intro h
            apply hr₀
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))
        exact hfa.trans hfb.symm
      · have hDeq : D = {d} := by
          ext t
          constructor
          · intro ht
            exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hDcard t ht d hd)
          · intro ht
            exact Finset.mem_singleton.mp ht ▸ hd
        subst D
        have hdr₀ : c r₀ ≠ c d ∨ c r₁ ≠ c d := by
          by_cases h : c r₀ = c d
          · exact Or.inr (fun h₁ ↦ hrne (h.trans h₁.symm))
          · exact Or.inl h
        obtain ⟨r, hr, hrd⟩ :
            ∃ r : V, r ∉ ({a, b} : Finset V) ∧ c r ≠ c d := by
          rcases hdr₀ with h | h
          · exact ⟨r₀, hr₀, h⟩
          · exact ⟨r₁, hr₁, h⟩
        have herasea : ({a, b} : Finset V).erase a = {b} := by
          ext t
          simp [habne]
        have heraseb : ({a, b} : Finset V).erase b = {a} := by
          ext t
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨htb, hta | htb'⟩
            · exact hta
            · exact (htb htb').elim
          · intro hta
            refine ⟨?_, Or.inl hta⟩
            intro htb
            exact habne (hta.symm.trans htb)
        obtain ⟨wa, hwa, hawa, hrawa⟩ :=
          separator_vertex_attaches hsymm hirr (D := ({a, b} : Finset V))
            (d := a) (u := r) (by simp) hr
            (by rw [herasea]; exact htwo ({b} : Finset V) (by simp))
        obtain ⟨wb, hwb, hbwb, hrawb⟩ :=
          separator_vertex_attaches hsymm hirr (D := ({a, b} : Finset V))
            (d := b) (u := r) (by simp) hr
            (by rw [heraseb]; exact htwo ({a} : Finset V) (by simp))
        have hfrwa : f r = f wa := hrawa.elim fun p ↦
          walk_eq_away_singleton hsymm hirr hc hf hrd p
        have hfrwb : f r = f wb := hrawb.elim fun p ↦
          walk_eq_away_singleton hsymm hirr hc hf hrd p
        have hwaned : wa ≠ d := by
          intro h
          subst wa
          have hcrd : c r = c d := hrawa.elim fun p ↦
            walk_label_eq hsymm hirr hc p
          exact hrd hcrd
        have hwbneg : wb ≠ d := by
          intro h
          subst wb
          have hcrd : c r = c d := hrawb.elim fun p ↦
            walk_label_eq hsymm hirr hc p
          exact hrd hcrd
        have hfawa : f a = f wa := hf a (by simpa using habD.1)
          wa (by simpa using hwaned)
            (deleteEdge_of_target_not_endpoints (by simpa using hwa) hawa)
        have hfbwb : f b = f wb := hf b (by simpa using habD.2)
          wb (by simpa using hwbneg)
            (deleteEdge_of_target_not_endpoints (by simpa using hwb) hbwb)
        exact hfawa.trans (hfrwa.symm.trans (hfrwb.trans hfbwb.symm))
    rcases hremoved with h | h
    · exact h.1 ▸ h.2 ▸ hab
    · exact h.1 ▸ h.2 ▸ hab.symm
  · exact hf x hx y hy ⟨hxy, hremoved⟩

omit [Fintype V] [DecidableEq V] in
lemma connectedAway_of_relation_subset
    {g₀ g₁ : V → V → Prop} {D : Finset V}
    (hsub : ∀ ⦃u v⦄, g₀ u v → g₁ u v)
    (hconn : ConnectedAway g₀ D) :
    ConnectedAway g₁ D := by
  intro f hf u hu v hv
  apply hconn f
  · intro a ha b hb hab
    exact hf a ha b hb (hsub hab)
  · exact hu
  · exact hv

private theorem exists_edge_avoiding
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (htwo : TwoConnected g) (hcard : 3 ≤ Fintype.card V) (q : V) :
    ∃ x y, x ≠ q ∧ y ≠ q ∧ g x y := by
  classical
  let W := {x : V // x ∉ ({q} : Finset V)}
  have hWcard : 1 < Fintype.card W := by
    have hcom := Fintype.card_subtype_compl (fun x : V ↦ x = q)
    have heq : Fintype.card {x : V // x = q} = 1 := by simp
    rw [heq] at hcom
    change 1 < Fintype.card {x : V // x ∉ ({q} : Finset V)}
    simp only [Finset.mem_singleton]
    rw [hcom]
    omega
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hWcard
  have hconn : ConnectedAway g {q} := htwo {q} (by simp)
  have hpre := (connectedAway_iff_preconnected g hsymm hirr {q}).mp hconn
  have hreach := hpre u v
  apply hreach.elim
  intro p
  cases p with
  | nil => exact (huv rfl).elim
  | cons hab p =>
      exact ⟨u, p.getVert 0, by simpa using u.property,
        by simpa using (p.getVert 0).property, by simpa using hab⟩

omit [DecidableEq V] in
private lemma relationEdgeCount_deleteEdge_lt
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {a b : V} (hab : g a b) :
    relationEdgeCount (deleteEdge g a b)
        (deleteEdge_symmetric hsymm a b) (deleteEdge_irreflexive hirr a b) <
      relationEdgeCount g hsymm hirr := by
  classical
  let E₀ := Finset.univ.filter fun p : V × V ↦ deleteEdge g a b p.1 p.2
  let E₁ := Finset.univ.filter fun p : V × V ↦ g p.1 p.2
  have hstrict : E₀ ⊂ E₁ := by
    constructor
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp'.1⟩
    · intro hback
      have habE₁ : (a, b) ∈ E₁ := by simp [E₁, hab]
      have habE₀ := hback habE₁
      have hdeleted := (Finset.mem_filter.mp habE₀).2
      exact hdeleted.2 (Or.inl ⟨rfl, rfl⟩)
  change E₀.card < E₁.card
  exact Finset.card_lt_card hstrict

/-- In a 2-connected graph, the two ends of some edge away from one specified vertex can be deleted. -/
theorem exists_edge_delete_connected_avoiding
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (htwo : TwoConnected g) (hcard : 3 ≤ Fintype.card V) (q : V) :
    ∃ x y, x ≠ q ∧ y ≠ q ∧ g x y ∧ ConnectedAway g {x, y} := by
  classical
  generalize hn : relationEdgeCount g hsymm hirr = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
      obtain ⟨a, b, haq, hbq, hab⟩ :=
        exists_edge_avoiding hsymm hirr htwo hcard q
      by_cases hconn : ConnectedAway g {a, b}
      · exact ⟨a, b, haq, hbq, hab, hconn⟩
      · let g' := deleteEdge g a b
        have hsymm' : Symmetric g' := deleteEdge_symmetric hsymm a b
        have hirr' : Irreflexive g' := deleteEdge_irreflexive hirr a b
        have htwo' : TwoConnected g' :=
          twoConnected_deleteEdge_of_separating hsymm hirr htwo hconn
        have hlt : relationEdgeCount g' hsymm' hirr' < n := by
          rw [← hn]
          exact relationEdgeCount_deleteEdge_lt hsymm hirr hab
        obtain ⟨x, y, hxq, hyq, hxy, hxyconn⟩ :=
          ih (relationEdgeCount g' hsymm' hirr') hlt hsymm' hirr' htwo' rfl
        refine ⟨x, y, hxq, hyq, hxy.1, ?_⟩
        exact connectedAway_of_relation_subset
          (fun {_ _} (hedge : g' _ _) ↦ hedge.1) hxyconn

/-- Edge deletions produce a spanning 2-connected relation with no separating edge. -/
theorem exists_edge_stable_subrelation
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (htwo : TwoConnected g) :
    ∃ h : V → V → Prop,
      Symmetric h ∧ Irreflexive h ∧ TwoConnected h ∧
      (∀ ⦃u v⦄, h u v → g u v) ∧
      ∀ ⦃u v⦄, h u v → ConnectedAway h {u, v} := by
  classical
  generalize hn : relationEdgeCount g hsymm hirr = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
      by_cases hstable : ∀ ⦃u v⦄, g u v → ConnectedAway g {u, v}
      · exact ⟨g, hsymm, hirr, htwo, fun {_ _} hedge ↦ hedge, hstable⟩
      · push_neg at hstable
        obtain ⟨u, v, huv, hfail⟩ := hstable
        let g' := deleteEdge g u v
        have hsymm' : Symmetric g' := deleteEdge_symmetric hsymm u v
        have hirr' : Irreflexive g' := deleteEdge_irreflexive hirr u v
        have htwo' : TwoConnected g' :=
          twoConnected_deleteEdge_of_separating hsymm hirr htwo hfail
        have hlt : relationEdgeCount g' hsymm' hirr' < n := by
          rw [← hn]
          exact relationEdgeCount_deleteEdge_lt hsymm hirr huv
        obtain ⟨k, hksymm, hkirr, hktwo, hksub, hkstable⟩ :=
          ih (relationEdgeCount g' hsymm' hirr') hlt hsymm' hirr' htwo' rfl
        exact ⟨k, hksymm, hkirr, hktwo,
          fun _ _ h ↦ (hksub h).1, hkstable⟩

/-- A surviving vertex has a surviving neighbor after deletion of at most one vertex. -/
theorem exists_neighbor_twoConnected_away
    (hsymm : Symmetric g)
    (hcard : 3 ≤ Fintype.card V) (htwo : TwoConnected g)
    (D : Finset V) (hDcard : D.card ≤ 1)
    (a : V) (haD : a ∉ D) :
    ∃ b ∉ D, g a b := by
  classical
  have hsmall : (insert a D).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    have hinsert := Finset.card_insert_le a D
    omega
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_not_mem_of_card_lt_card hsmall
  have hbD : b ∉ D := fun hbD ↦ hb (Finset.mem_insert_of_mem hbD)
  have hba : b ≠ a := fun h ↦ hb (h ▸ Finset.mem_insert_self a D)
  by_contra hnone
  push_neg at hnone
  let f : V → Bool := fun u ↦ decide (u = a)
  have hedge : ∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v := by
    intro u hu v hv huv
    by_cases hua : u = a
    · subst u
      exact (hnone v hv huv).elim
    by_cases hva : v = a
    · subst v
      exact (hnone u hu (hsymm huv)).elim
    · simp [f, hua, hva]
  have heq := htwo D hDcard f hedge a haD b hbD
  simp [f, hba, Ne.symm hba] at heq

/-- A 2-connected graph with three vertices has three pairwise distinct edges. -/
theorem exists_three_distinct_edges
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 3 ≤ Fintype.card V) (htwo : TwoConnected g) :
    ∃ v p q x y,
      p ≠ q ∧ x ≠ v ∧ y ≠ v ∧ g v p ∧ g v q ∧ g x y := by
  classical
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v : V := Classical.choice hnonempty
  obtain ⟨p, -, hvp⟩ :=
    exists_neighbor_twoConnected_away hsymm hcard htwo ∅ (by simp) v (by simp)
  have hvpne : v ≠ p := fun h ↦ hirr v (h ▸ hvp)
  obtain ⟨q, hqp, hvq⟩ :=
    exists_neighbor_twoConnected_away hsymm hcard htwo {p} (by simp) v
      (by simpa using hvpne)
  obtain ⟨x, y, hxv, hyv, hxy, -⟩ :=
    exists_edge_delete_connected_avoiding hsymm hirr htwo hcard v
  exact ⟨v, p, q, x, y, by simpa using Ne.symm (by simpa using hqp),
    hxv, hyv, hvp, hvq, hxy⟩

end CycleMidpoint
