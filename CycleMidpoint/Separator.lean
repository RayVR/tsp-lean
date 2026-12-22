import CycleMidpoint.Reachability

namespace CycleMidpoint

variable {V : Type} [DecidableEq V]
variable {g : V → V → Prop} {D : Finset V}

omit [DecidableEq V] in
/-- Disconnection gives a nonconstant Boolean separator label. -/
theorem not_connectedAway_iff :
    ¬ConnectedAway g D ↔
      ∃ f : V → Bool,
        (∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v) ∧
          ∃ u ∉ D, ∃ v ∉ D, f u ≠ f v := by
  constructor
  · intro h
    simp only [ConnectedAway] at h
    push_neg at h
    exact h
  · rintro ⟨f, hedge, u, hu, v, hv, huv⟩
    intro hconnected
    exact huv (hconnected f hedge u hu v hv)

/-- A noncontractible edge has a separating triple that contains its ends. -/
theorem exists_separator_of_noncontractible_edge
    {x y : V} (hxy : g x y) (hnot : ¬Contractible g x y) :
    ∃ z : V, ∃ f : V → Bool,
      (∀ u ∉ ({x, y, z} : Finset V),
        ∀ v ∉ ({x, y, z} : Finset V), g u v → f u = f v) ∧
      ∃ u ∉ ({x, y, z} : Finset V),
        ∃ v ∉ ({x, y, z} : Finset V), f u ≠ f v := by
  have hfailed : ¬∀ z : V, ConnectedAway g {x, y, z} := by
    intro hall
    exact hnot ⟨hxy, hall⟩
  push_neg at hfailed
  obtain ⟨z, hz⟩ := hfailed
  obtain ⟨f, hedge, u, hu, v, hv, huv⟩ :=
    not_connectedAway_iff.mp hz
  exact ⟨z, f, hedge, u, hu, v, hv, huv⟩

/-- Contractibility does not depend on the order of the two edge ends. -/
theorem contractible_comm (hsymm : Symmetric g) {x y : V} :
    Contractible g x y ↔ Contractible g y x := by
  constructor
  · rintro ⟨hxy, hall⟩
    refine ⟨hsymm hxy, fun z ↦ ?_⟩
    have hset : ({y, x, z} : Finset V) = {x, y, z} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    exact hall z
  · rintro ⟨hyx, hall⟩
    refine ⟨hsymm hyx, fun z ↦ ?_⟩
    have hset : ({x, y, z} : Finset V) = {y, x, z} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    exact hall z

variable [Fintype V]

/-- A minimal separator has at most two vertices and loses separation after each deletion. -/
theorem exists_minimal_separator
    (hnot : ¬ThreeConnected g) :
    ∃ D : Finset V,
      D.card ≤ 2 ∧ ¬ConnectedAway g D ∧
        ∀ d ∈ D, ConnectedAway g (D.erase d) := by
  classical
  have hexists : ∃ D : Finset V, D.card ≤ 2 ∧ ¬ConnectedAway g D := by
    unfold ThreeConnected at hnot
    push_neg at hnot
    exact hnot
  let A : Finset (Finset V) :=
    Finset.univ.filter fun D ↦ D.card ≤ 2 ∧ ¬ConnectedAway g D
  have hA : A.Nonempty := by
    obtain ⟨D, hcard, hfail⟩ := hexists
    exact ⟨D, by simp [A, hcard, hfail]⟩
  obtain ⟨D, hDA, hmin⟩ := Finset.exists_min_image A Finset.card hA
  have hspec : D.card ≤ 2 ∧ ¬ConnectedAway g D := by
    simpa [A] using hDA
  refine ⟨D, hspec.1, hspec.2, ?_⟩
  intro d hd
  apply Classical.byContradiction
  intro hfail
  have heraseA : D.erase d ∈ A := by
    simp [A, hfail]
    exact (Finset.card_erase_le (s := D) (a := d)).trans hspec.1
  have hle := hmin (D.erase d) heraseA
  rw [Finset.card_erase_of_mem hd] at hle
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨d, hd⟩
  omega

omit [Fintype V] in
/-- Each vertex of a minimal separator has an edge to each component after deletion. -/
theorem separator_vertex_attaches
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D : Finset V} {d u : V}
    (hd : d ∈ D) (hu : u ∉ D)
    (hconnected : ConnectedAway g (D.erase d)) :
    ∃ (w : V) (hw : w ∉ D), g d w ∧
      (awayGraph g hsymm hirr D).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  classical
  let G := awayGraph g hsymm hirr D
  by_contra hnone
  push_neg at hnone
  let q : V → Bool := fun z ↦
    if hz : z ∉ D then decide (G.Reachable ⟨u, hu⟩ ⟨z, hz⟩) else false
  have hedge : ∀ x ∉ D.erase d, ∀ y ∉ D.erase d, g x y → q x = q y := by
    intro x hx y hy hxy
    by_cases hxD : x ∈ D
    · have hxd : x = d := by
        by_contra hne
        exact hx (Finset.mem_erase.mpr ⟨hne, hxD⟩)
      subst x
      have hyD : y ∉ D := by
        intro hyD
        have hyd : y = d := by
          by_contra hne
          exact hy (Finset.mem_erase.mpr ⟨hne, hyD⟩)
        subst y
        exact hirr d hxy
      have hnreach : ¬G.Reachable ⟨u, hu⟩ ⟨y, hyD⟩ := by
        intro hr
        exact hnone y hyD hxy hr
      simp [q, hd, hyD, hnreach]
    by_cases hyD : y ∈ D
    · have hyd : y = d := by
        by_contra hne
        exact hy (Finset.mem_erase.mpr ⟨hne, hyD⟩)
      subst y
      have hnreach : ¬G.Reachable ⟨u, hu⟩ ⟨x, hxD⟩ := by
        intro hr
        exact hnone x hxD (hsymm hxy) hr
      simp [q, hd, hxD, hnreach]
    · have hreach :
          G.Reachable ⟨u, hu⟩ ⟨x, hxD⟩ ↔
            G.Reachable ⟨u, hu⟩ ⟨y, hyD⟩ := by
        constructor
        · intro hr
          exact hr.trans (show G.Adj ⟨x, hxD⟩ ⟨y, hyD⟩ from hxy).reachable
        · intro hr
          exact hr.trans (show G.Adj ⟨y, hyD⟩ ⟨x, hxD⟩ from hsymm hxy).reachable
      simp only [q, dif_pos hxD, dif_pos hyD]
      exact decide_eq_decide.mpr hreach
  have heq := hconnected q hedge u (by simp [hu]) d (by simp [hd])
  have hreach_u : G.Reachable ⟨u, hu⟩ ⟨u, hu⟩ := .rfl
  simp [q, hu, hd, hreach_u] at heq

omit [Fintype V] in
/-- Each vertex of a separating triple attaches to each component after deletion. -/
theorem separating_triple_vertex_attaches
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hthree : ThreeConnected g)
    {D : Finset V} (hDcard : D.card ≤ 3)
    {d u : V} (hd : d ∈ D) (hu : u ∉ D) :
    ∃ (w : V) (hw : w ∉ D), g d w ∧
      (awayGraph g hsymm hirr D).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  apply separator_vertex_attaches hsymm hirr hd hu
  apply hthree
  rw [Finset.card_erase_of_mem hd]
  omega

end CycleMidpoint
