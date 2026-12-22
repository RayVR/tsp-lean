import CycleMidpoint.Localization
import CycleMidpoint.EndSide
import CycleMidpoint.TwoConnectedEdge
import CycleMidpoint.ProtectedClique

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

/-- A cover of size two also covers the third vertex of each such separator. -/
theorem separator_third_mem_fixed_edge
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hthree : ThreeConnected g)
    {a b x y : V} (hab : g a b)
    (hx : x ∉ ({a, b} : Finset V)) (hy : y ∉ ({a, b} : Finset V))
    (hxy : g x y) (hnot : ¬Contractible g x y)
    (hcover : ∀ ⦃p q⦄, Contractible g p q →
      p = a ∨ p = b ∨ q = a ∨ q = b) :
    ∃ z ∈ ({a, b} : Finset V), ¬ConnectedAway g {x, y, z} := by
  classical
  obtain ⟨z, f, hedge, u, hu, v, hv, huv⟩ :=
    exists_separator_of_noncontractible_edge hxy hnot
  have hfail : ¬ConnectedAway g {x, y, z} :=
    not_connectedAway_iff.mpr ⟨f, hedge, u, hu, v, hv, huv⟩
  by_cases hz : z ∈ ({a, b} : Finset V)
  · exact ⟨z, hz, hfail⟩
  · obtain ⟨r, hr, havoid⟩ :=
      exists_component_avoiding_adjacent hsymm hirr hedge hu hv huv hab
    obtain ⟨p, hpC, q, hpqcon⟩ :=
      exists_contractible_incident_component hsymm hirr hthree hxy hfail hr
    have hpab := havoid p hpC
    have hqside := componentVertices_edge hsymm hirr hr hpC hpqcon.1
    rcases hcover hpqcon with hpa | hpb | hqa | hqb
    · exact (hpab.1 hpa).elim
    · exact (hpab.2 hpb).elim
    · subst q
      rcases hqside with haC | haD
      · exact ((havoid a haC).1 rfl).elim
      · rcases Finset.mem_insert.mp haD with hax | haD
        · exact (hx (by simp [hax])).elim
        rcases Finset.mem_insert.mp haD with hay | haz
        · exact (hy (by simp [hay])).elim
        · exact (hz (by simp [Finset.mem_singleton.mp haz])).elim
    · subst q
      rcases hqside with hbC | hbD
      · exact ((havoid b hbC).2 rfl).elim
      · rcases Finset.mem_insert.mp hbD with hbx | hbD
        · exact (hx (by simp [hbx])).elim
        rcases Finset.mem_insert.mp hbD with hby | hbz
        · exact (hy (by simp [hby])).elim
        · exact (hz (by simp [Finset.mem_singleton.mp hbz])).elim

omit [Fintype V] in
/-- Connectivity after deletion holds on the complement subtype. -/
theorem connectedAway_complement_subtype
    {D : Finset V} (hconn : ConnectedAway g D) :
    ConnectedAway (fun u v : {w : V // w ∉ D} ↦ g u v) ∅ := by
  classical
  intro f hf u _ v _
  let F : V → Bool := fun w ↦ if hw : w ∉ D then f ⟨w, hw⟩ else false
  have hFedge : ∀ a ∉ D, ∀ b ∉ D, g a b → F a = F b := by
    intro a ha b hb hab
    simp only [F, dif_pos ha, dif_pos hb]
    exact hf ⟨a, ha⟩ (by simp) ⟨b, hb⟩ (by simp) hab
  have heq := hconn F hFedge u u.property v v.property
  simpa [F, u.property, v.property] using heq

/-- A complement subtype has the expected cardinality. -/
theorem card_complement_subtype (D : Finset V) :
    Fintype.card {w : V // w ∉ D} = Fintype.card V - D.card := by
  classical
  have hcom := Fintype.card_subtype_compl (fun w : V ↦ w ∈ D)
  have hmem : Fintype.card {w : V // w ∈ D} = D.card := Fintype.card_coe D
  rw [hmem] at hcom
  exact hcom

omit [Fintype V] in
/-- The other protected vertex has no surviving neighbor after a protected separation. -/
theorem no_neighbor_of_protected_separator
    {a b : V} (habne : a ≠ b)
    (x y : {w : V // w ∉ ({a, b} : Finset V)})
    (hconn : ConnectedAway
      (fun u v : {w : V // w ∉ ({a, b} : Finset V)} ↦ g u v) {x, y})
    (hfail : ¬ConnectedAway g {x.1, y.1, a})
    (w : {v : V // v ∉ ({a, b} : Finset V)})
    (hw : w ∉ ({x, y} : Finset _)) :
    ¬g b w := by
  classical
  obtain ⟨f, hf, p, hp, q, hq, hpq⟩ := not_connectedAway_iff.mp hfail
  intro hbw
  have hbD : b ∉ ({x.1, y.1, a} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact x.property (by simp [h])
    · exact y.property (by simp [h])
    · exact habne h.symm
  have hwD : w.1 ∉ ({x.1, y.1, a} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · apply hw
      exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
    · apply hw
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
    · exact w.property (by simp [h])
  have hfbw : f b = f w := hf b hbD w hwD hbw
  have all_eq_b (t : V) (ht : t ∉ ({x.1, y.1, a} : Finset V)) : f t = f b := by
    by_cases htb : t = b
    · exact congrArg f htb
    have htfix : t ∉ ({a, b} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hta | htb')
      · exact ht (by simp [hta])
      · exact htb htb'
    let tW : {v : V // v ∉ ({a, b} : Finset V)} := ⟨t, htfix⟩
    have htxy : tW ∉ ({x, y} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact ht (Finset.mem_insert.mpr
          (Or.inl (congrArg Subtype.val h)))
      · exact ht (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_insert.mpr
            (Or.inl (congrArg Subtype.val h)))))
    have outside (s : {v : V // v ∉ ({a, b} : Finset V)})
        (hs : s ∉ ({x, y} : Finset _)) :
        s.1 ∉ ({x.1, y.1, a} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · apply hs
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
      · apply hs
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
      · exact s.property (by simp [h])
    have htw : f t = f w := hconn (fun s ↦ f s)
      (fun u hu v hv huv ↦ hf u (outside u hu) v (outside v hv) huv)
      tW htxy w hw
    exact htw.trans hfbw.symm
  exact hpq ((all_eq_b p hp).trans (all_eq_b q hq).symm)

omit [Fintype V] in
/-- A proper end side and a protected separator give a two-vertex separator. -/
theorem protected_boundary_separates
    (hsymm : Symmetric g) {a b : V}
    {A : Finset {w : V // w ∉ ({a, b} : Finset V)}}
    {q x y : {w : V // w ∉ ({a, b} : Finset V)}}
    (hside : BoundarySide
      (fun u v : {w : V // w ∉ ({a, b} : Finset V)} ↦ g u v) A q)
    (hxA : x ∈ A) (hyA : y ∈ A)
    (hnbr : ∀ w, w ≠ q → w ∉ ({x, y} : Finset _) → ¬g b w)
    {o : {w : V // w ∉ ({a, b} : Finset V)}}
    (ho : o ∉ insert q A) :
    ¬ConnectedAway g {a, q.1} := by
  classical
  let emb : {w : V // w ∉ ({a, b} : Finset V)} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let C : Finset V := insert b (A.map emb)
  have hxC : x.1 ∈ C := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_map.mpr ⟨x, hxA, rfl⟩
  have hoC : o.1 ∉ C := by
    simp only [C, Finset.mem_insert, Finset.mem_map, not_or]
    constructor
    · intro hob
      exact o.property (by simp [hob])
    · rintro ⟨w, hwA, hw⟩
      have how : o = w := Subtype.ext hw.symm
      exact ho (Finset.mem_insert_of_mem (how ▸ hwA))
  have hxdel : x.1 ∉ ({a, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hxa | hxq)
    · exact x.property (by simp [hxa])
    · exact hside.2.1 (Subtype.ext hxq.symm ▸ hxA)
  have hodel : o.1 ∉ ({a, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hoa | hoq)
    · exact o.property (by simp [hoa])
    · exact ho (by simp [Subtype.ext hoq])
  have edge_closed {u v : V} (huC : u ∈ C)
      (hvdel : v ∉ ({a, q.1} : Finset V)) (huv : g u v) : v ∈ C := by
    rcases Finset.mem_insert.mp huC with hub | huAmap
    · subst u
      have hva : v ≠ a := fun h ↦ hvdel (by simp [h])
      by_cases hvb : v = b
      · simp [C, hvb]
      · let vW : {w : V // w ∉ ({a, b} : Finset V)} :=
          ⟨v, by simp [hva, hvb]⟩
        by_cases hvxy : vW ∈ ({x, y} : Finset _)
        · rcases Finset.mem_insert.mp hvxy with hvx | hvy
          · have : vW ∈ A := hvx ▸ hxA
            exact Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨vW, this, rfl⟩)
          · have : vW ∈ A := Finset.mem_singleton.mp hvy ▸ hyA
            exact Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨vW, this, rfl⟩)
        · have hvq : vW ≠ q := by
            intro h
            exact hvdel (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h))))
          exact (hnbr vW hvq hvxy huv).elim
    · obtain ⟨uW, huWA, huvval⟩ := Finset.mem_map.mp huAmap
      have hua : u = uW.1 := huvval.symm
      by_cases hvb : v = b
      · simp [C, hvb]
      · have hva : v ≠ a := fun h ↦ hvdel (by simp [h])
        let vW : {w : V // w ∉ ({a, b} : Finset V)} :=
          ⟨v, by simp [hva, hvb]⟩
        have huWvW : g uW vW := by simpa [vW, hua] using huv
        rcases hside.2.2 huWA huWvW with hvA | hvq
        · exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨vW, hvA, rfl⟩)
        · apply (hvdel (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr
              (congrArg Subtype.val hvq))))).elim
  let f : V → Bool := fun v ↦ decide (v ∈ C)
  have hedge : ∀ u ∉ ({a, q.1} : Finset V),
      ∀ v ∉ ({a, q.1} : Finset V), g u v → f u = f v := by
    intro u hu v hv huv
    by_cases huC : u ∈ C
    · have hvC := edge_closed huC hv huv
      simp [f, huC, hvC]
    · by_cases hvC : v ∈ C
      · have huC' := edge_closed hvC hu (hsymm huv)
        exact (huC huC').elim
      · simp [f, huC, hvC]
  intro hconn
  have heq := hconn f hedge x hxdel o hodel
  simp [f, hxC, hoC] at heq

omit [Fintype V] in
/-- A one-edge end side and a protected separator give a two-vertex separator. -/
theorem singleton_boundary_separates
    (hsymm : Symmetric g) {a b : V} (habne : a ≠ b)
    (q y : {w : V // w ∉ ({a, b} : Finset V)})
    (hside : BoundarySide
      (fun u v : {w : V // w ∉ ({a, b} : Finset V)} ↦ g u v) {y} q)
    (hfail : ¬ConnectedAway g {q.1, y.1, a}) :
    ¬ConnectedAway g {a, q.1} := by
  classical
  obtain ⟨f, hf, p, hp, r, hr, hpr⟩ := not_connectedAway_iff.mp hfail
  let F : V → Bool := fun v ↦ if v = y.1 then f b else f v
  have hbOld : b ∉ ({q.1, y.1, a} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hbq | hby | hba)
    · exact q.property (by simp [hbq])
    · exact y.property (by simp [hby])
    · exact habne hba.symm
  have edge_from_y (v : V) (hv : v ∉ ({a, q.1} : Finset V))
      (hyv : g y.1 v) : F y.1 = F v := by
    by_cases hvb : v = b
    · subst v
      simp [F]
    have hva : v ≠ a := fun h ↦ hv (by simp [h])
    let vW : {w : V // w ∉ ({a, b} : Finset V)} :=
      ⟨v, by simp [hva, hvb]⟩
    rcases hside.2.2 (by simp) (show g y vW from hyv) with hvy | hvq
    · have hvyeq : v = y.1 := congrArg Subtype.val (Finset.mem_singleton.mp hvy)
      simp [F, hvyeq]
    · apply (hv (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr
          (congrArg Subtype.val hvq))))).elim
  have hedge : ∀ u ∉ ({a, q.1} : Finset V),
      ∀ v ∉ ({a, q.1} : Finset V), g u v → F u = F v := by
    intro u hu v hv huv
    by_cases huy : u = y.1
    · subst u
      exact edge_from_y v hv huv
    · by_cases hvy : v = y.1
      · subst v
        exact (edge_from_y u hu (hsymm huv)).symm
      · have huOld : u ∉ ({q.1, y.1, a} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (huq | huy' | hua)
          · exact hu (by simp [huq])
          · exact huy huy'
          · exact hu (by simp [hua])
        have hvOld : v ∉ ({q.1, y.1, a} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hvq | hvy' | hva)
          · exact hv (by simp [hvq])
          · exact hvy hvy'
          · exact hv (by simp [hva])
        simpa [F, huy, hvy] using hf u huOld v hvOld huv
  have hpNew : p ∉ ({a, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hpa | hpq')
    · exact hp (by simp [hpa])
    · exact hp (by simp [hpq'])
  have hrNew : r ∉ ({a, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hra | hrq)
    · exact hr (by simp [hra])
    · exact hr (by simp [hrq])
  have hpY : p ≠ y.1 := fun h ↦ hp (by simp [h])
  have hrY : r ≠ y.1 := fun h ↦ hr (by simp [h])
  intro hconn
  have heq := hconn F hedge p hpNew r hrNew
  simp [F, hpY, hrY] at heq
  exact hpr heq

/-- Three-connectivity makes the two exceptional vertices neighbors of the protected vertex. -/
theorem protected_vertex_adjacent_endpoints
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g)
    {a b : V} (habne : a ≠ b)
    (x y : {w : V // w ∉ ({a, b} : Finset V)})
    (hnbr : ∀ w, w ∉ ({x, y} : Finset _) → ¬g b w) :
    g b x ∧ g b y := by
  classical
  have hbx : g b x := by
    have hbD : b ∉ ({a, y.1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hba | hbt)
      · exact habne hba.symm
      · exact y.property (by simp [hbt])
    obtain ⟨n, hnD, hbn⟩ :=
      exists_neighbor_away hsymm hcard hthree {a, y.1} Finset.card_le_two b hbD
    have hna : n ≠ a := fun h ↦ hnD (by simp [h])
    have hny : n ≠ y.1 := fun h ↦ hnD (by simp [h])
    have hnb : n ≠ b := fun h ↦ hirr b (h ▸ hbn)
    let nW : {w : V // w ∉ ({a, b} : Finset V)} :=
      ⟨n, by simp [hna, hnb]⟩
    have hnmem : nW ∈ ({x, y} : Finset _) := by
      by_contra h
      exact hnbr nW h hbn
    rcases Finset.mem_insert.mp hnmem with hnxmem | hnymem
    · have hnval : n = x.1 := congrArg Subtype.val hnxmem
      rw [hnval] at hbn
      exact hbn
    · exact (hny (congrArg Subtype.val (Finset.mem_singleton.mp hnymem))).elim
  have hby : g b y := by
    have hbD : b ∉ ({a, x.1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hba | hbx')
      · exact habne hba.symm
      · exact x.property (by simp [hbx'])
    obtain ⟨n, hnD, hbn⟩ :=
      exists_neighbor_away hsymm hcard hthree {a, x.1} Finset.card_le_two b hbD
    have hna : n ≠ a := fun h ↦ hnD (by simp [h])
    have hnx : n ≠ x.1 := fun h ↦ hnD (by simp [h])
    have hnb : n ≠ b := fun h ↦ hirr b (h ▸ hbn)
    let nW : {w : V // w ∉ ({a, b} : Finset V)} :=
      ⟨n, by simp [hna, hnb]⟩
    have hnmem : nW ∈ ({x, y} : Finset _) := by
      apply Classical.byContradiction
      intro hnot
      exact hnbr nW hnot hbn
    rcases Finset.mem_insert.mp hnmem with hnxmem | hnymem
    · exact (hnx (congrArg Subtype.val hnxmem)).elim
    · have hnval : n = y.1 :=
        congrArg Subtype.val (Finset.mem_singleton.mp hnymem)
      rw [hnval] at hbn
      exact hbn
  exact ⟨hbx, hby⟩

omit [Fintype V] in
/-- The first protected vertex has no surviving neighbor after the second protected separator. -/
theorem no_neighbor_of_second_protected_separator
    {a b : V} (habne : a ≠ b)
    (x y : {w : V // w ∉ ({a, b} : Finset V)})
    (hconn : ConnectedAway
      (fun u v : {w : V // w ∉ ({a, b} : Finset V)} ↦ g u v) {x, y})
    (hfail : ¬ConnectedAway g {x.1, y.1, b})
    (w : {v : V // v ∉ ({a, b} : Finset V)})
    (hw : w ∉ ({x, y} : Finset _)) :
    ¬g a w := by
  classical
  obtain ⟨f, hf, p, hp, q, hq, hpq⟩ := not_connectedAway_iff.mp hfail
  intro haw
  have haD : a ∉ ({x.1, y.1, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact x.property (by simp [h])
    · exact y.property (by simp [h])
    · exact habne h
  have hwD : w.1 ∉ ({x.1, y.1, b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · apply hw
      exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
    · apply hw
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
    · exact w.property (by simp [h])
  have hfaw : f a = f w := hf a haD w hwD haw
  have all_eq_a (t : V) (ht : t ∉ ({x.1, y.1, b} : Finset V)) : f t = f a := by
    by_cases hta : t = a
    · exact congrArg f hta
    have htfix : t ∉ ({a, b} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hta' | htb)
      · exact hta hta'
      · exact ht (by simp [htb])
    let tW : {v : V // v ∉ ({a, b} : Finset V)} := ⟨t, htfix⟩
    have htxy : tW ∉ ({x, y} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact ht (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h)))
      · exact ht (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_insert.mpr
            (Or.inl (congrArg Subtype.val h)))))
    have outside (s : {v : V // v ∉ ({a, b} : Finset V)})
        (hs : s ∉ ({x, y} : Finset _)) :
        s.1 ∉ ({x.1, y.1, b} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · apply hs
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
      · apply hs
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
      · exact s.property (by simp [h])
    have htw : f t = f w := hconn (fun s ↦ f s)
      (fun u hu v hv huv ↦ hf u (outside u hu) v (outside v hv) huv)
      tW htxy w hw
    exact htw.trans hfaw.symm
  exact hpq ((all_eq_a p hp).trans (all_eq_a q hq).symm)

/-- Three-connectivity gives the two neighbors for the second protected separator. -/
theorem first_protected_adjacent_endpoints
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g)
    {a b : V} (habne : a ≠ b)
    (x y : {w : V // w ∉ ({a, b} : Finset V)})
    (hnbr : ∀ w, w ∉ ({x, y} : Finset _) → ¬g a w) :
    g a x ∧ g a y := by
  classical
  have hax : g a x := by
    have haD : a ∉ ({b, y.1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hab | hay)
      · exact habne hab
      · exact y.property (by simp [hay])
    obtain ⟨n, hnD, han⟩ :=
      exists_neighbor_away hsymm hcard hthree {b, y.1} Finset.card_le_two a haD
    have hnb : n ≠ b := fun h ↦ hnD (by simp [h])
    have hny : n ≠ y.1 := fun h ↦ hnD (by simp [h])
    have hna : n ≠ a := fun h ↦ hirr a (h ▸ han)
    let nW : {w : V // w ∉ ({a, b} : Finset V)} :=
      ⟨n, by simp [hna, hnb]⟩
    have hnmem : nW ∈ ({x, y} : Finset _) := by
      apply Classical.byContradiction
      intro hnot
      exact hnbr nW hnot han
    rcases Finset.mem_insert.mp hnmem with hnxmem | hnymem
    · have hnval : n = x.1 := congrArg Subtype.val hnxmem
      rw [hnval] at han
      exact han
    · exact (hny (congrArg Subtype.val (Finset.mem_singleton.mp hnymem))).elim
  have hay : g a y := by
    have haD : a ∉ ({b, x.1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hab | hax')
      · exact habne hab
      · exact x.property (by simp [hax'])
    obtain ⟨n, hnD, han⟩ :=
      exists_neighbor_away hsymm hcard hthree {b, x.1} Finset.card_le_two a haD
    have hnb : n ≠ b := fun h ↦ hnD (by simp [h])
    have hnx : n ≠ x.1 := fun h ↦ hnD (by simp [h])
    have hna : n ≠ a := fun h ↦ hirr a (h ▸ han)
    let nW : {w : V // w ∉ ({a, b} : Finset V)} :=
      ⟨n, by simp [hna, hnb]⟩
    have hnmem : nW ∈ ({x, y} : Finset _) := by
      apply Classical.byContradiction
      intro hnot
      exact hnbr nW hnot han
    rcases Finset.mem_insert.mp hnmem with hnxmem | hnymem
    · exact (hnx (congrArg Subtype.val hnxmem)).elim
    · have hnval : n = y.1 :=
        congrArg Subtype.val (Finset.mem_singleton.mp hnymem)
      rw [hnval] at han
      exact han
  exact ⟨hax, hay⟩

/-- Two stable edges with the first protected separator have the same ends. -/
theorem edges_eq_of_first_protected_separator
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g)
    {a b : V} (habne : a ≠ b)
    (x y u v : {w : V // w ∉ ({a, b} : Finset V)})
    (hxyconn : ConnectedAway (fun r s ↦ g r.1 s.1) {x, y})
    (huvconn : ConnectedAway (fun r s ↦ g r.1 s.1) {u, v})
    (hxyfail : ¬ConnectedAway g {x.1, y.1, a})
    (huvfail : ¬ConnectedAway g {u.1, v.1, a}) :
    ({x, y} : Finset _) = {u, v} := by
  classical
  have hnxy (w) (hw : w ∉ ({x, y} : Finset _)) : ¬g b w :=
    no_neighbor_of_protected_separator habne x y hxyconn hxyfail w hw
  have hnuv (w) (hw : w ∉ ({u, v} : Finset _)) : ¬g b w :=
    no_neighbor_of_protected_separator habne u v huvconn huvfail w hw
  have hbu := (protected_vertex_adjacent_endpoints hsymm hirr hcard hthree
    habne u v hnuv).1
  have hbv := (protected_vertex_adjacent_endpoints hsymm hirr hcard hthree
    habne u v hnuv).2
  have hbx := (protected_vertex_adjacent_endpoints hsymm hirr hcard hthree
    habne x y hnxy).1
  have hby := (protected_vertex_adjacent_endpoints hsymm hirr hcard hthree
    habne x y hnxy).2
  apply Finset.Subset.antisymm
  · intro w hw
    by_contra h
    rcases Finset.mem_insert.mp hw with hwx | hwy
    · subst w
      exact hnuv x h hbx
    · have hwy' := Finset.mem_singleton.mp hwy
      subst w
      exact hnuv y h hby
  · intro w hw
    by_contra h
    rcases Finset.mem_insert.mp hw with hwu | hwv
    · subst w
      exact hnxy u h hbu
    · have hwv' := Finset.mem_singleton.mp hwv
      subst w
      exact hnxy v h hbv

/-- Two stable edges with the second protected separator have the same ends. -/
theorem edges_eq_of_second_protected_separator
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g)
    {a b : V} (habne : a ≠ b)
    (x y u v : {w : V // w ∉ ({a, b} : Finset V)})
    (hxyconn : ConnectedAway (fun r s ↦ g r.1 s.1) {x, y})
    (huvconn : ConnectedAway (fun r s ↦ g r.1 s.1) {u, v})
    (hxyfail : ¬ConnectedAway g {x.1, y.1, b})
    (huvfail : ¬ConnectedAway g {u.1, v.1, b}) :
    ({x, y} : Finset _) = {u, v} := by
  classical
  have hnxy (w) (hw : w ∉ ({x, y} : Finset _)) : ¬g a w :=
    no_neighbor_of_second_protected_separator habne x y hxyconn hxyfail w hw
  have hnuv (w) (hw : w ∉ ({u, v} : Finset _)) : ¬g a w :=
    no_neighbor_of_second_protected_separator habne u v huvconn huvfail w hw
  have hau := (first_protected_adjacent_endpoints hsymm hirr hcard hthree
    habne u v hnuv).1
  have hav := (first_protected_adjacent_endpoints hsymm hirr hcard hthree
    habne u v hnuv).2
  have hax := (first_protected_adjacent_endpoints hsymm hirr hcard hthree
    habne x y hnxy).1
  have hay := (first_protected_adjacent_endpoints hsymm hirr hcard hthree
    habne x y hnxy).2
  apply Finset.Subset.antisymm
  · intro w hw
    by_contra h
    rcases Finset.mem_insert.mp hw with hwx | hwy
    · subst w
      exact hnuv x h hax
    · have hwy' := Finset.mem_singleton.mp hwy
      subst w
      exact hnuv y h hay
  · intro w hw
    by_contra h
    rcases Finset.mem_insert.mp hw with hwu | hwv
    · subst w
      exact hnxy u h hau
    · have hwv' := Finset.mem_singleton.mp hwv
      subst w
      exact hnxy v h hav

/-- A 2-connected complement forbids a two-vertex cover of contractible edges. -/
theorem no_fixed_edge_cover_of_twoConnected_complement
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g)
    {a b : V} (hab : g a b)
    (htwo : TwoConnected
      (fun u v : {w : V // w ∉ ({a, b} : Finset V)} ↦ g u v))
    (hcover : ∀ ⦃p q⦄, Contractible g p q →
      p = a ∨ p = b ∨ q = a ∨ q = b) : False := by
  classical
  let W := {w : V // w ∉ ({a, b} : Finset V)}
  let h : W → W → Prop := fun u v ↦ g u v
  have habne : a ≠ b := fun h ↦ hirr a (h ▸ hab)
  have hWcard : 3 ≤ Fintype.card W := by
    rw [card_complement_subtype]
    have hDcard : ({a, b} : Finset V).card = 2 := by simp [habne]
    rw [hDcard]
    omega
  have hhsymm : Symmetric h := fun _ _ e ↦ hsymm e
  have hhirr : Irreflexive h := fun u e ↦ hirr u e
  obtain ⟨k, hksymm, hkirr, hktwo, hksub, hkstable⟩ :=
    exists_edge_stable_subrelation hhsymm hhirr htwo
  obtain ⟨c, p, q, x, y, hpq, hxc, hyc, hcp, hcq, hxy⟩ :=
    exists_three_distinct_edges hksymm hkirr hWcard hktwo
  have edge_data (r s : W) (hrs : k r s) :
      ∃ z, (z = a ∨ z = b) ∧ ¬ConnectedAway g {r.1, s.1, z} := by
    have hrsH : h r s := hksub hrs
    have hnot : ¬Contractible g r.1 s.1 := by
      intro hcon
      rcases hcover hcon with hra | hrb | hsa | hsb
      · exact r.property (by simp [hra])
      · exact r.property (by simp [hrb])
      · exact s.property (by simp [hsa])
      · exact s.property (by simp [hsb])
    obtain ⟨z, hz, hfail⟩ := separator_third_mem_fixed_edge
      hsymm hirr hthree hab r.property s.property hrsH hnot hcover
    exact ⟨z, by simpa using hz, hfail⟩
  have conn_data (r s : W) (hrs : k r s) : ConnectedAway h {r, s} := by
    exact connectedAway_of_relation_subset hksub (hkstable hrs)
  obtain ⟨z₁, hz₁, hfail₁⟩ := edge_data c p hcp
  obtain ⟨z₂, hz₂, hfail₂⟩ := edge_data c q hcq
  obtain ⟨z₃, hz₃, hfail₃⟩ := edge_data x y hxy
  have hconn₁ := conn_data c p hcp
  have hconn₂ := conn_data c q hcq
  have hconn₃ := conn_data x y hxy
  have hE₁₂ : ({c, p} : Finset W) ≠ {c, q} := by
    intro heq
    have hpMem : p ∈ ({c, q} : Finset W) := by
      rw [← heq]
      simp
    rcases Finset.mem_insert.mp hpMem with hpc | hpq'
    · exact hkirr c (hpc.symm ▸ hcp)
    · exact hpq (Finset.mem_singleton.mp hpq')
  have hE₁₃ : ({c, p} : Finset W) ≠ {x, y} := by
    intro heq
    have hcMem : c ∈ ({x, y} : Finset W) := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hcMem with hcx | hcy
    · exact hxc hcx.symm
    · exact hyc (Finset.mem_singleton.mp hcy).symm
  have hE₂₃ : ({c, q} : Finset W) ≠ {x, y} := by
    intro heq
    have hcMem : c ∈ ({x, y} : Finset W) := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hcMem with hcx | hcy
    · exact hxc hcx.symm
    · exact hyc (Finset.mem_singleton.mp hcy).symm
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;>
      rcases hz₃ with rfl | rfl
  · exact hE₁₂ (edges_eq_of_first_protected_separator hsymm hirr hcard hthree
      habne c p c q hconn₁ hconn₂ hfail₁ hfail₂)
  · exact hE₁₂ (edges_eq_of_first_protected_separator hsymm hirr hcard hthree
      habne c p c q hconn₁ hconn₂ hfail₁ hfail₂)
  · exact hE₁₃ (edges_eq_of_first_protected_separator hsymm hirr hcard hthree
      habne c p x y hconn₁ hconn₃ hfail₁ hfail₃)
  · exact hE₂₃ (edges_eq_of_second_protected_separator hsymm hirr hcard hthree
      habne c q x y hconn₂ hconn₃ hfail₂ hfail₃)
  · exact hE₂₃ (edges_eq_of_first_protected_separator hsymm hirr hcard hthree
      habne c q x y hconn₂ hconn₃ hfail₂ hfail₃)
  · exact hE₁₃ (edges_eq_of_second_protected_separator hsymm hirr hcard hthree
      habne c p x y hconn₁ hconn₃ hfail₁ hfail₃)
  · exact hE₁₂ (edges_eq_of_second_protected_separator hsymm hirr hcard hthree
      habne c p c q hconn₁ hconn₂ hfail₁ hfail₂)
  · exact hE₁₂ (edges_eq_of_second_protected_separator hsymm hirr hcard hthree
      habne c p c q hconn₁ hconn₂ hfail₁ hfail₂)

omit [Fintype V] in
/-- If the first protected vertex is the separator, a proper end side contradicts 3-connectivity. -/
theorem first_separator_proper_end_contradiction
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hthree : ThreeConnected g)
    {a b : V} (hab : g a b)
    {A : Finset {w : V // w ∉ ({a, b} : Finset V)}}
    {q x y o : {w : V // w ∉ ({a, b} : Finset V)}}
    (hside : BoundarySide (fun u v ↦ g u.1 v.1) A q)
    (hxA : x ∈ A) (hyA : y ∈ A) (ho : o ∉ insert q A)
    (hconn : ConnectedAway (fun u v ↦ g u.1 v.1) {x, y})
    (hfail : ¬ConnectedAway g {x.1, y.1, a}) : False := by
  have habne : a ≠ b := fun h ↦ hirr a (h ▸ hab)
  have hnbr (w) (hwq : w ≠ q) (hw : w ∉ ({x, y} : Finset _)) : ¬g b w :=
    no_neighbor_of_protected_separator habne x y hconn hfail w hw
  exact (protected_boundary_separates hsymm hside hxA hyA hnbr ho)
    (hthree {a, q.1} Finset.card_le_two)

omit [Fintype V] in
/-- If the second protected vertex is the separator, a proper end side contradicts 3-connectivity. -/
theorem second_separator_proper_end_contradiction
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hthree : ThreeConnected g)
    {a b : V} (hab : g a b)
    {A : Finset {w : V // w ∉ ({a, b} : Finset V)}}
    {q x y o : {w : V // w ∉ ({a, b} : Finset V)}}
    (hside : BoundarySide (fun u v ↦ g u.1 v.1) A q)
    (hxA : x ∈ A) (hyA : y ∈ A) (ho : o ∉ insert q A)
    (hconn : ConnectedAway (fun u v ↦ g u.1 v.1) {x, y})
    (hfail : ¬ConnectedAway g {x.1, y.1, b}) : False := by
  classical
  have habne : a ≠ b := fun h ↦ hirr a (h ▸ hab)
  let C : Finset V := insert a (A.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hxC : x.1 ∈ C := Finset.mem_insert_of_mem
    (Finset.mem_map.mpr ⟨x, hxA, rfl⟩)
  have hoC : o.1 ∉ C := by
    simp only [C, Finset.mem_insert, Finset.mem_map, not_or]
    constructor
    · intro hoa
      exact o.property (by simp [hoa])
    · rintro ⟨w, hwA, hw⟩
      exact ho (Finset.mem_insert_of_mem (Subtype.ext hw.symm ▸ hwA))
  have hxdel : x.1 ∉ ({b, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hxb | hxq)
    · exact x.property (by simp [hxb])
    · exact hside.2.1 (Subtype.ext hxq.symm ▸ hxA)
  have hodel : o.1 ∉ ({b, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hob | hoq)
    · exact o.property (by simp [hob])
    · exact ho (by simp [Subtype.ext hoq])
  have hnbr (w) (hw : w ∉ ({x, y} : Finset _)) : ¬g a w :=
    no_neighbor_of_second_protected_separator habne x y hconn hfail w hw
  have edge_closed {u v : V} (huC : u ∈ C)
      (hvdel : v ∉ ({b, q.1} : Finset V)) (huv : g u v) : v ∈ C := by
    rcases Finset.mem_insert.mp huC with hua | huAmap
    · subst u
      have hvb : v ≠ b := fun h ↦ hvdel (by simp [h])
      by_cases hva : v = a
      · simp [C, hva]
      let vW : {w : V // w ∉ ({a, b} : Finset V)} := ⟨v, by simp [hva, hvb]⟩
      by_cases hvxy : vW ∈ ({x, y} : Finset _)
      · rcases Finset.mem_insert.mp hvxy with hvx | hvy
        · exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨vW, hvx ▸ hxA, rfl⟩)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨vW, Finset.mem_singleton.mp hvy ▸ hyA, rfl⟩)
      · exact (hnbr vW hvxy huv).elim
    · obtain ⟨uW, huWA, huvval⟩ := Finset.mem_map.mp huAmap
      have hua : u = uW.1 := huvval.symm
      by_cases hva : v = a
      · simp [C, hva]
      have hvb : v ≠ b := fun h ↦ hvdel (by simp [h])
      let vW : {w : V // w ∉ ({a, b} : Finset V)} := ⟨v, by simp [hva, hvb]⟩
      have huWvW : g uW vW := by simpa [vW, hua] using huv
      rcases hside.2.2 huWA huWvW with hvA | hvq
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨vW, hvA, rfl⟩)
      · exact (hvdel (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr
            (congrArg Subtype.val hvq))))).elim
  let f : V → Bool := fun v ↦ decide (v ∈ C)
  have hedge : ∀ u ∉ ({b, q.1} : Finset V),
      ∀ v ∉ ({b, q.1} : Finset V), g u v → f u = f v := by
    intro u hu v hv huv
    by_cases huC : u ∈ C
    · have hvC := edge_closed huC hv huv
      simp [f, huC, hvC]
    · by_cases hvC : v ∈ C
      · exact (huC (edge_closed hvC hu (hsymm huv))).elim
      · simp [f, huC, hvC]
  have hcut : ¬ConnectedAway g {b, q.1} := by
    intro hconn'
    have heq := hconn' f hedge x hxdel o hodel
    simp [f, hxC, hoC] at heq
  exact hcut (hthree {b, q.1} Finset.card_le_two)

omit [Fintype V] in
/-- A one-edge end side with the second protected separator contradicts 3-connectivity. -/
theorem singleton_second_boundary_separates
    (hsymm : Symmetric g) {a b : V}
    (q y : {w : V // w ∉ ({a, b} : Finset V)})
    (hside : BoundarySide (fun u v ↦ g u.1 v.1) {y} q)
    (hfail : ¬ConnectedAway g {q.1, y.1, b}) :
    ¬ConnectedAway g {b, q.1} := by
  classical
  obtain ⟨f, hf, p, hp, r, hr, hpr⟩ := not_connectedAway_iff.mp hfail
  let F : V → Bool := fun v ↦ if v = y.1 then f a else f v
  have edge_from_y (v : V) (hv : v ∉ ({b, q.1} : Finset V))
      (hyv : g y.1 v) : F y.1 = F v := by
    by_cases hva : v = a
    · subst v
      simp [F]
    have hvb : v ≠ b := fun h ↦ hv (by simp [h])
    let vW : {w : V // w ∉ ({a, b} : Finset V)} := ⟨v, by simp [hva, hvb]⟩
    rcases hside.2.2 (by simp) (show g y vW from hyv) with hvy | hvq
    · have hvyeq : v = y.1 :=
        congrArg Subtype.val (Finset.mem_singleton.mp hvy)
      subst v
      simp [F]
    · exact (hv (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr
          (congrArg Subtype.val hvq))))).elim
  have hedge : ∀ u ∉ ({b, q.1} : Finset V),
      ∀ v ∉ ({b, q.1} : Finset V), g u v → F u = F v := by
    intro u hu v hv huv
    by_cases huy : u = y.1
    · subst u
      exact edge_from_y v hv huv
    · by_cases hvy : v = y.1
      · subst v
        exact (edge_from_y u hu (hsymm huv)).symm
      · have huOld : u ∉ ({q.1, y.1, b} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (huq | huy' | hub)
          · exact hu (by simp [huq])
          · exact huy huy'
          · exact hu (by simp [hub])
        have hvOld : v ∉ ({q.1, y.1, b} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hvq | hvy' | hvb)
          · exact hv (by simp [hvq])
          · exact hvy hvy'
          · exact hv (by simp [hvb])
        simpa [F, huy, hvy] using hf u huOld v hvOld huv
  have hpNew : p ∉ ({b, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hpb | hpq')
    · exact hp (by simp [hpb])
    · exact hp (by simp [hpq'])
  have hrNew : r ∉ ({b, q.1} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hrb | hrq)
    · exact hr (by simp [hrb])
    · exact hr (by simp [hrq])
  have hpY : p ≠ y.1 := fun h ↦ hp (by simp [h])
  have hrY : r ≠ y.1 := fun h ↦ hr (by simp [h])
  intro hconn
  have heq := hconn F hedge p hpNew r hrNew
  simp [F, hpY, hrY] at heq
  exact hpr heq

/-- A non-2-connected complement also forbids a two-vertex cover. -/
theorem no_fixed_edge_cover_of_nonTwoConnected_complement
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g)
    {a b : V} (hab : g a b)
    (hnottwo : ¬TwoConnected
      (fun u v : {w : V // w ∉ ({a, b} : Finset V)} ↦ g u v))
    (hcover : ∀ ⦃p q⦄, Contractible g p q →
      p = a ∨ p = b ∨ q = a ∨ q = b) : False := by
  classical
  let W := {w : V // w ∉ ({a, b} : Finset V)}
  let h : W → W → Prop := fun u v ↦ g u v
  have habne : a ≠ b := fun e ↦ hirr a (e ▸ hab)
  have hWcard : 3 ≤ Fintype.card W := by
    rw [card_complement_subtype]
    have hDcard : ({a, b} : Finset V).card = 2 := by simp [habne]
    rw [hDcard]
    omega
  have hhsymm : Symmetric h := fun _ _ e ↦ hsymm e
  have hhirr : Irreflexive h := fun u e ↦ hirr u e
  have hconn : ConnectedAway h ∅ := connectedAway_complement_subtype
    (hthree {a, b} Finset.card_le_two)
  obtain ⟨A, q, hmin, o, ho⟩ :=
    exists_proper_minimum_boundarySide (g := h) (by omega)
      hhsymm hconn hnottwo
  by_cases hAone : A.card = 1
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hAone
    obtain ⟨r, hr, hrq⟩ := hmin.1.exists_adj_boundary hhsymm hconn
    have hry : r = y := by simpa using hr
    subst r
    have hnot : ¬Contractible g y.1 q.1 := by
      intro hcon
      rcases hcover hcon with hya | hyb | hqa | hqb
      · exact y.property (by simp [hya])
      · exact y.property (by simp [hyb])
      · exact q.property (by simp [hqa])
      · exact q.property (by simp [hqb])
    obtain ⟨z, hz, hfail⟩ := separator_third_mem_fixed_edge
      hsymm hirr hthree hab y.property q.property hrq hnot hcover
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hza | hzb
    · subst z
      have hfail' : ¬ConnectedAway g {q.1, y.1, a} := by
        have hset : ({q.1, y.1, a} : Finset V) = {y.1, q.1, a} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hset]
        exact hfail
      exact (singleton_boundary_separates (g := g) (a := a) (b := b)
        hsymm habne q y hmin.1 hfail')
        (hthree {a, q.1} Finset.card_le_two)
    · subst z
      have hfail' : ¬ConnectedAway g {q.1, y.1, b} := by
        have hset : ({q.1, y.1, b} : Finset V) = {y.1, q.1, b} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hset]
        exact hfail
      exact (singleton_second_boundary_separates (g := g) (a := a) (b := b)
        hsymm q y hmin.1 hfail')
        (hthree {b, q.1} Finset.card_le_two)
  · have hAcard : 2 ≤ A.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr hmin.1.1
      omega
    let B := insert q A
    have hBcard : 3 ≤ Fintype.card {w : W // w ∈ B} := by
      rw [Fintype.card_coe]
      have hqA := hmin.1.2.1
      rw [Finset.card_insert_of_not_mem hqA]
      omega
    let qB : {w : W // w ∈ B} := ⟨q, Finset.mem_insert_self q A⟩
    have htwoB : TwoConnected (inducedRel h B) :=
      hmin.twoConnected_induced hhsymm hconn
    obtain ⟨xB, yB, hxq, hyq, hxy, hlocal⟩ :=
      exists_edge_delete_connected_avoiding
        (inducedRel_symmetric hhsymm B) (inducedRel_irreflexive hhirr B)
        htwoB hBcard qB
    let x : W := xB.1
    let y : W := yB.1
    have hxA : x ∈ A := by
      rcases Finset.mem_insert.mp xB.property with hxqv | hxA
      · exact (hxq (by apply Subtype.ext; exact hxqv)).elim
      · exact hxA
    have hyA : y ∈ A := by
      rcases Finset.mem_insert.mp yB.property with hyqv | hyA
      · exact (hyq (by apply Subtype.ext; exact hyqv)).elim
      · exact hyA
    have hglobal : ConnectedAway h {x, y} := by
      apply hmin.1.connectedAway_delete_pair hhsymm hconn hxA hyA
      exact hlocal
    have hxyg : g x.1 y.1 := hxy
    have hnot : ¬Contractible g x.1 y.1 := by
      intro hcon
      rcases hcover hcon with hxa | hxb | hya | hyb
      · exact x.property (by simp [hxa])
      · exact x.property (by simp [hxb])
      · exact y.property (by simp [hya])
      · exact y.property (by simp [hyb])
    obtain ⟨z, hz, hfail⟩ := separator_third_mem_fixed_edge
      hsymm hirr hthree hab x.property y.property hxyg hnot hcover
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hza | hzb
    · subst z
      exact first_separator_proper_end_contradiction hsymm hirr hthree
        hab hmin.1 hxA hyA ho hglobal hfail
    · subst z
      exact second_separator_proper_end_contradiction hsymm hirr hthree
        hab hmin.1 hxA hyA ho hglobal hfail

/-- Each fixed edge has a disjoint contractible edge. -/
theorem fixedEdgeAvoidance
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g) :
    FixedEdgeAvoidance g := by
  classical
  intro a b hab
  by_contra hnone
  push_neg at hnone
  have hcover : ∀ ⦃p q⦄, Contractible g p q →
      p = a ∨ p = b ∨ q = a ∨ q = b := by
    intro p q hpq
    by_cases hpa : p = a
    · exact Or.inl hpa
    by_cases hpb : p = b
    · exact Or.inr (Or.inl hpb)
    by_cases hqa : q = a
    · exact Or.inr (Or.inr (Or.inl hqa))
    exact Or.inr (Or.inr (Or.inr (hnone p q hpq hpa hpb hqa)))
  by_cases htwo : TwoConnected
      (fun u v : {w : V // w ∉ ({a, b} : Finset V)} ↦ g u v)
  · exact no_fixed_edge_cover_of_twoConnected_complement
      hsymm hirr hcard hthree hab htwo hcover
  · exact no_fixed_edge_cover_of_nonTwoConnected_complement
      hsymm hirr hcard hthree hab htwo hcover

/-- A protected clique of size at most two has a disjoint contractible edge. -/
theorem exists_adjacent_pair_avoiding_clique
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 5 ≤ Fintype.card V) (hthree : ThreeConnected g)
    (S : Finset V) (hScard : S.card ≤ 2) (hSclique : Clique g S) :
    ∃ x y, x ∉ S ∧ y ∉ S ∧ g x y ∧
      ∀ z, ConnectedAway g {x, y, z} :=
  exists_adjacent_pair_avoiding_clique_of_fixed_edge hsymm hcard hthree
    (fixedEdgeAvoidance hsymm hirr hcard hthree) S hScard hSclique

end CycleMidpoint
