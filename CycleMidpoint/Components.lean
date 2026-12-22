import CycleMidpoint.Separator

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

/-- The component that contains `r` after vertex deletion. -/
noncomputable def componentVertices
    (g : V → V → Prop) (hsymm : Symmetric g) (hirr : Irreflexive g)
    (D : Finset V) (r : V) (hr : r ∉ D) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    ∃ hv : v ∉ D,
      (awayGraph g hsymm hirr D).Reachable ⟨r, hr⟩ ⟨v, hv⟩

@[simp]
lemma mem_componentVertices
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D : Finset V} {r : V} (hr : r ∉ D) {v : V} :
    v ∈ componentVertices g hsymm hirr D r hr ↔
      ∃ hv : v ∉ D,
        (awayGraph g hsymm hirr D).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
  classical
  simp [componentVertices]

lemma componentVertices_disjoint_deleted
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D : Finset V} {r : V} (hr : r ∉ D)
    {v : V} (hv : v ∈ componentVertices g hsymm hirr D r hr) :
    v ∉ D := by
  exact (mem_componentVertices hsymm hirr hr |>.mp hv).choose

/-- An edge from a component stays in the component or enters the deleted set. -/
lemma componentVertices_edge
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D : Finset V} {r : V} (hr : r ∉ D)
    {u v : V}
    (hu : u ∈ componentVertices g hsymm hirr D r hr)
    (huv : g u v) :
    v ∈ componentVertices g hsymm hirr D r hr ∨ v ∈ D := by
  classical
  by_cases hvD : v ∈ D
  · exact Or.inr hvD
  · left
    obtain ⟨huD, hru⟩ := mem_componentVertices hsymm hirr hr |>.mp hu
    apply mem_componentVertices hsymm hirr hr |>.mpr
    exact ⟨hvD, hru.trans (show
      (awayGraph g hsymm hirr D).Adj ⟨u, huD⟩ ⟨v, hvD⟩ from huv).reachable⟩

omit [Fintype V] [DecidableEq V] in
lemma label_eq_of_reachable
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D : Finset V} {f : V → Bool}
    (hf : ∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v)
    {r s : V} {hr : r ∉ D} {hs : s ∉ D}
    (hrs : (awayGraph g hsymm hirr D).Reachable ⟨r, hr⟩ ⟨s, hs⟩) :
    f r = f s := by
  have walk_const : ∀ {a b : {v : V // v ∉ D}}
      (p : (awayGraph g hsymm hirr D).Walk a b), f a = f b := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons u v w huv p ih =>
        exact (hf u u.property v v.property huv).trans ih
  exact hrs.elim walk_const

/-- One component after deletion avoids the two ends of a retained edge. -/
theorem exists_component_avoiding_adjacent
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D : Finset V} {f : V → Bool}
    (hf : ∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v)
    {p q x y : V} (hp : p ∉ D) (hq : q ∉ D)
    (hpq : f p ≠ f q) (hxy : g x y) :
    ∃ (r : V) (hr : r ∉ D),
      ∀ v ∈ componentVertices g hsymm hirr D r hr, v ≠ x ∧ v ≠ y := by
  classical
  have select_away (t : V) (ht : t ∉ D) :
      ∃ r, r ∉ D ∧ f r ≠ f t := by
    by_cases hpt : f p ≠ f t
    · exact ⟨p, hp, hpt⟩
    · have hpe : f p = f t := not_ne_iff.mp hpt
      exact ⟨q, hq, fun hqt ↦ hpq (hpe.trans hqt.symm)⟩
  by_cases hxD : x ∈ D
  · by_cases hyD : y ∈ D
    · refine ⟨p, hp, ?_⟩
      intro v hv
      have hvD := componentVertices_disjoint_deleted hsymm hirr hp hv
      exact ⟨fun h ↦ hvD (h ▸ hxD), fun h ↦ hvD (h ▸ hyD)⟩
    · obtain ⟨r, hr, hry⟩ := select_away y hyD
      refine ⟨r, hr, ?_⟩
      intro v hv
      obtain ⟨hvD, hrv⟩ := mem_componentVertices hsymm hirr hr |>.mp hv
      have hfrv := label_eq_of_reachable hsymm hirr hf hrv
      refine ⟨fun h ↦ hvD (h ▸ hxD), ?_⟩
      intro h
      subst v
      exact hry hfrv
  · by_cases hyD : y ∈ D
    · obtain ⟨r, hr, hrx⟩ := select_away x hxD
      refine ⟨r, hr, ?_⟩
      intro v hv
      obtain ⟨hvD, hrv⟩ := mem_componentVertices hsymm hirr hr |>.mp hv
      have hfrv := label_eq_of_reachable hsymm hirr hf hrv
      refine ⟨?_, fun h ↦ hvD (h ▸ hyD)⟩
      intro h
      subst v
      exact hrx hfrv
    · have hfxyeq : f x = f y := hf x hxD y hyD hxy
      obtain ⟨r, hr, hrx⟩ := select_away x hxD
      refine ⟨r, hr, ?_⟩
      intro v hv
      obtain ⟨hvD, hrv⟩ := mem_componentVertices hsymm hirr hr |>.mp hv
      have hfrv := label_eq_of_reachable hsymm hirr hf hrv
      constructor
      · intro h
        subst v
        exact hrx hfrv
      · intro h
        subst v
        exact hrx (hfrv.trans hfxyeq.symm)

/-- A walk in a smaller component stays in a containing component. -/
lemma walk_stays_in_component
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    {D₀ D₁ : Finset V} {r₀ r₁ : V}
    (hr₀ : r₀ ∉ D₀) (hr₁ : r₁ ∉ D₁)
    (havoid : ∀ v ∈ componentVertices g hsymm hirr D₁ r₁ hr₁, v ∉ D₀)
    {a b : {v : V // v ∉ D₁}}
    (ha₀ : a.1 ∈ componentVertices g hsymm hirr D₀ r₀ hr₀)
    (ha₁ : a.1 ∈ componentVertices g hsymm hirr D₁ r₁ hr₁)
    (p : (awayGraph g hsymm hirr D₁).Walk a b) :
    b.1 ∈ componentVertices g hsymm hirr D₀ r₀ hr₀ := by
  induction p with
  | nil => exact ha₀
  | @cons u v w huv p ih =>
      have hv₁ : v.1 ∈ componentVertices g hsymm hirr D₁ r₁ hr₁ := by
        rcases componentVertices_edge hsymm hirr hr₁ ha₁ huv with h | h
        · exact h
        · exact (v.property h).elim
      have hv₀ : v.1 ∈ componentVertices g hsymm hirr D₀ r₀ hr₀ := by
        rcases componentVertices_edge hsymm hirr hr₀ ha₀ huv with h | h
        · exact h
        · exact (havoid v hv₁ h).elim
      exact ih hv₀ hv₁

end CycleMidpoint
