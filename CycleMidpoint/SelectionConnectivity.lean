import CycleMidpoint.ProtectedLeafTorso

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

omit [Fintype V] in
/-- Three-connectivity makes labels constant after two vertex deletions. -/
theorem ThreeConnected.labels_away_two
    (hthree : ThreeConnected g) (x y : V)
    (f : V → Bool)
    (hedge : ∀ u ∉ ({x, y} : Finset V),
      ∀ v ∉ ({x, y} : Finset V), g u v → f u = f v) :
    ∀ u ∉ ({x, y} : Finset V),
      ∀ v ∉ ({x, y} : Finset V), f u = f v :=
  hthree {x, y} Finset.card_le_two f hedge

/-- Deletion of one vertex bypasses one unavailable edge. -/
theorem ThreeConnected.labels_away_one_except_edge
    (hcard : 4 ≤ Fintype.card V)
    (hthree : ThreeConnected g)
    {c x y : V} (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (f : V → Bool)
    (hedge : ∀ u ∉ ({c} : Finset V), ∀ v ∉ ({c} : Finset V), g u v →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ f u = f v) :
    ∀ u ∉ ({c} : Finset V), ∀ v ∉ ({c} : Finset V), f u = f v := by
  have hsmall : ({c, x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    have hle : ({c, x, y} : Finset V).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_not_mem_of_card_lt_card hsmall
  have hzc : z ≠ c := by simpa [eq_comm] using fun h ↦ hz (by simp [h])
  have hzx : z ≠ x := by simpa [eq_comm] using fun h ↦ hz (by simp [h])
  have hzy : z ≠ y := by simpa [eq_comm] using fun h ↦ hz (by simp [h])
  have hedge_x : ∀ u ∉ ({c, x} : Finset V),
      ∀ v ∉ ({c, x} : Finset V), g u v → f u = f v := by
    intro u hu v hv huv
    have hus : u ≠ c ∧ u ≠ x := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hu
    have hvs : v ≠ c ∧ v ≠ x := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv
    rcases hedge u (by simpa using hus.1) v (by simpa using hvs.1) huv with h | h | h
    · exact (hu (by simp [h.1])).elim
    · exact (hv (by simp [h.2])).elim
    · exact h
  have hedge_y : ∀ u ∉ ({c, y} : Finset V),
      ∀ v ∉ ({c, y} : Finset V), g u v → f u = f v := by
    intro u hu v hv huv
    have hus : u ≠ c ∧ u ≠ y := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hu
    have hvs : v ≠ c ∧ v ≠ y := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv
    rcases hedge u (by simpa using hus.1) v (by simpa using hvs.1) huv with h | h | h
    · exact (hv (by simp [h.2])).elim
    · exact (hu (by simp [h.1])).elim
    · exact h
  have hxz : f x = f z :=
    hthree {c, y} Finset.card_le_two f hedge_y x (by simp [hcx.symm, hxy]) z
      (by simp [hzc, hzy])
  have hyz : f y = f z :=
    hthree {c, x} Finset.card_le_two f hedge_x y (by simp [hcy.symm, hxy.symm]) z
      (by simp [hzc, hzx])
  have hall : ∀ u ∉ ({c} : Finset V), f u = f z := by
    intro u hu
    by_cases hux : u = x
    · exact hux ▸ hxz
    exact (hthree {c, x} Finset.card_le_two f hedge_x u (by
      have huc : u ≠ c := by simpa using hu
      simp [huc, hux]) z
      (by simp [hzc, hzx])).trans rfl
  intro u hu v hv
  exact (hall u hu).trans (hall v hv).symm

/-- A robust pair bypasses one unavailable edge, except at order four. -/
theorem pair_labels_except_edge_or_order_four
    (hcard : 4 ≤ Fintype.card V)
    {c d x y : V}
    (hpair : ∀ z, ConnectedAway g {c, d, z})
    (hcx : c ≠ x) (hdx : d ≠ x) (hxy : x ≠ y)
    (f : V → Bool)
    (hedge : ∀ u ∉ ({c, d} : Finset V), ∀ v ∉ ({c, d} : Finset V), g u v →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ f u = f v) :
    (∀ u ∉ ({c, d} : Finset V),
      ∀ v ∉ ({c, d} : Finset V), f u = f v) ∨
    (Fintype.card V = 4 ∧
      ∀ u ∉ ({c, d} : Finset V), u = x ∨ u = y) := by
  by_cases hz : ∃ z, z ∉ ({c, d, x, y} : Finset V)
  · obtain ⟨z, hz⟩ := hz
    left
    have hzc : z ≠ c := by simpa [eq_comm] using fun h ↦ hz (by simp [h])
    have hzd : z ≠ d := by simpa [eq_comm] using fun h ↦ hz (by simp [h])
    have hzx : z ≠ x := by simpa [eq_comm] using fun h ↦ hz (by simp [h])
    have hzy : z ≠ y := by simpa [eq_comm] using fun h ↦ hz (by simp [h])
    have hedge_x : ∀ u ∉ ({c, d, x} : Finset V),
        ∀ v ∉ ({c, d, x} : Finset V), g u v → f u = f v := by
      intro u hu v hv huv
      have hus : u ≠ c ∧ u ≠ d ∧ u ≠ x := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hu
      have hvs : v ≠ c ∧ v ≠ d ∧ v ≠ x := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv
      rcases hedge u (by simp [hus.1, hus.2.1]) v (by simp [hvs.1, hvs.2.1]) huv with h | h | h
      · exact (hu (by simp [h.1])).elim
      · exact (hv (by simp [h.2])).elim
      · exact h
    have hedge_y : ∀ u ∉ ({c, d, y} : Finset V),
        ∀ v ∉ ({c, d, y} : Finset V), g u v → f u = f v := by
      intro u hu v hv huv
      have hus : u ≠ c ∧ u ≠ d ∧ u ≠ y := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hu
      have hvs : v ≠ c ∧ v ≠ d ∧ v ≠ y := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv
      rcases hedge u (by simp [hus.1, hus.2.1]) v (by simp [hvs.1, hvs.2.1]) huv with h | h | h
      · exact (hv (by simp [h.2])).elim
      · exact (hu (by simp [h.1])).elim
      · exact h
    have hxz : f x = f z :=
      hpair y f hedge_y x (by simp [hcx.symm, hdx.symm, hxy]) z (by simp [hzc, hzd, hzy])
    have hall : ∀ u ∉ ({c, d} : Finset V), f u = f z := by
      intro u hu
      by_cases hux : u = x
      · exact hux ▸ hxz
      exact hpair x f hedge_x u (by
        have hus : u ≠ c ∧ u ≠ d := by
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hu
        simp [hus.1, hus.2, hux]) z (by simp [hzc, hzd, hzx])
    intro u hu v hv
    exact (hall u hu).trans (hall v hv).symm
  · right
    push_neg at hz
    have hsub : (Finset.univ : Finset V) ⊆ {c, d, x, y} := by
      intro z _
      by_contra hnot
      exact hnot (hz z)
    have hupper : Fintype.card V ≤ 4 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card hsub).trans Finset.card_le_four
    refine ⟨by omega, ?_⟩
    intro u hu
    have humem : u ∈ ({c, d, x, y} : Finset V) := hsub (Finset.mem_univ u)
    simp only [Finset.mem_insert, Finset.mem_singleton] at humem
    rcases humem with huc | hud | hux | huy
    · exact (hu (by simp [huc])).elim
    · exact (hu (by simp [hud])).elim
    · exact Or.inl hux
    · exact Or.inr huy

/-- Select an even vertex, a robust pair, or the order-four case. -/
theorem select_even_or_robust_pair
    (hcard : 4 ≤ Fintype.card V)
    (hthree : ThreeConnected g)
    (S : Finset V) (EvenNode : V → Prop)
    (hpair : 5 ≤ Fintype.card V → ThreeConnected g →
      ∃ x y, x ∉ S ∧ y ∉ S ∧ g x y ∧
        ∀ z, ConnectedAway g {x, y, z}) :
    (∃ x, x ∉ S ∧ EvenNode x) ∨
    (Fintype.card V = 4 ∧ ∀ x ∉ S, ¬EvenNode x) ∨
    (∃ x y, x ∉ S ∧ y ∉ S ∧ g x y ∧
      (∀ z, ConnectedAway g {x, y, z}) ∧
      ∀ w ∉ S, ¬EvenNode w) := by
  by_cases heven : ∃ x, x ∉ S ∧ EvenNode x
  · exact Or.inl heven
  right
  have hnone : ∀ x ∉ S, ¬EvenNode x := by
    intro x hxS hxEven
    exact heven ⟨x, hxS, hxEven⟩
  by_cases hfour : Fintype.card V = 4
  · exact Or.inl ⟨hfour, hnone⟩
  right
  have hfive : 5 ≤ Fintype.card V := by omega
  obtain ⟨x, y, hxS, hyS, hxy, hrobust⟩ := hpair hfive hthree
  exact ⟨x, y, hxS, hyS, hxy, hrobust, hnone⟩

#print axioms ThreeConnected.labels_away_one_except_edge
#print axioms pair_labels_except_edge_or_order_four
#print axioms select_even_or_robust_pair

end CycleMidpoint
