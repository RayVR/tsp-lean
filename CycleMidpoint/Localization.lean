import CycleMidpoint.Components

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

/-- Each component behind a noncontractible edge contains an end of a contractible edge. -/
theorem exists_contractible_incident_component
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hthree : ThreeConnected g)
    {x y z r : V} (hxy : g x y)
    (hfail : ¬ConnectedAway g {x, y, z})
    (hr : r ∉ ({x, y, z} : Finset V)) :
    ∃ p ∈ componentVertices g hsymm hirr {x, y, z} r hr,
      ∃ q, Contractible g p q := by
  classical
  generalize hn :
    (componentVertices g hsymm hirr {x, y, z} r hr).card = n
  induction n using Nat.strong_induction_on generalizing x y z r with
  | h n ih =>
      let D₀ : Finset V := {x, y, z}
      let C₀ := componentVertices g hsymm hirr D₀ r hr
      obtain ⟨u, huD₀, hzu, hru⟩ :=
        separating_triple_vertex_attaches hsymm hirr hthree
          (D := D₀) Finset.card_le_three (d := z) (u := r)
          (by simp [D₀]) hr
      have huC₀ : u ∈ C₀ := by
        exact mem_componentVertices hsymm hirr hr |>.mpr ⟨huD₀, hru⟩
      by_cases hzucon : Contractible g z u
      · exact ⟨u, huC₀, z, (contractible_comm hsymm).mp hzucon⟩
      · obtain ⟨w, f, hf, p, hp, q, hq, hpq⟩ :=
          exists_separator_of_noncontractible_edge hzu hzucon
        let D₁ : Finset V := {z, u, w}
        have hfail₁ : ¬ConnectedAway g D₁ :=
          not_connectedAway_iff.mpr ⟨f, hf, p, hp, q, hq, hpq⟩
        obtain ⟨r₁, hr₁, havoidxy⟩ :=
          exists_component_avoiding_adjacent hsymm hirr hf hp hq hpq hxy
        let C₁ := componentVertices g hsymm hirr D₁ r₁ hr₁
        have havoidD₀ : ∀ v ∈ C₁, v ∉ D₀ := by
          intro v hvC₁ hvD₀
          have hxyne := havoidxy v hvC₁
          rcases Finset.mem_insert.mp hvD₀ with hvx | hv
          · exact hxyne.1 hvx
          rcases Finset.mem_insert.mp hv with hvy | hvz
          · exact hxyne.2 hvy
          · have hvD₁ : v ∉ D₁ :=
              componentVertices_disjoint_deleted hsymm hirr hr₁ hvC₁
            exact hvD₁ (by simp [D₁, Finset.mem_singleton.mp hvz])
        obtain ⟨d, hdD₁, hud, hr₁d⟩ :=
          separating_triple_vertex_attaches hsymm hirr hthree
            (D := D₁) Finset.card_le_three (d := u) (u := r₁)
            (by simp [D₁]) hr₁
        have hdC₁ : d ∈ C₁ :=
          mem_componentVertices hsymm hirr hr₁ |>.mpr ⟨hdD₁, hr₁d⟩
        have hdC₀ : d ∈ C₀ := by
          rcases componentVertices_edge hsymm hirr hr huC₀ hud with h | h
          · exact h
          · exact (havoidD₀ d hdC₁ h).elim
        have hCsub : C₁ ⊆ C₀ := by
          intro v hvC₁
          obtain ⟨hvD₁, hr₁v⟩ :=
            mem_componentVertices hsymm hirr hr₁ |>.mp hvC₁
          have hdv := hr₁d.symm.trans hr₁v
          apply hdv.elim
          intro walk
          exact walk_stays_in_component hsymm hirr hr hr₁ havoidD₀
            hdC₀ hdC₁ walk
        have huNotC₁ : u ∉ C₁ := by
          intro huC₁
          exact (componentVertices_disjoint_deleted hsymm hirr hr₁ huC₁)
            (by simp [D₁])
        have hCstrict : C₁ ⊂ C₀ := by
          exact ⟨hCsub, fun hback ↦ huNotC₁ (hback huC₀)⟩
        have hlt : C₁.card < n := by
          rw [← hn]
          exact Finset.card_lt_card hCstrict
        obtain ⟨a, haC₁, b, habcon⟩ :=
          ih C₁.card hlt hzu hfail₁ hr₁ rfl
        exact ⟨a, hCsub haC₁, b, habcon⟩

end CycleMidpoint
