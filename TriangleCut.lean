import CubicBlockCuts

/-!
# Triangle exclusion from edge cuts

A cubic graph with no square and a minimum cut of four between vertex pairs has no triangle.
Each vertex of a triangle has one neighbor outside the triangle.
Two of these outside neighbors are different because an equal pair gives a square.
The cut of the triangle has a maximum of three edges, but the cut limit is four.
-/

namespace CutParityLaw.Triangles

open Finset

noncomputable section

private theorem cubic_neighbor_partition {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    ∃ w : V, G.Adj x w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
      ∀ u : V, G.Adj x u → u = y ∨ u = z ∨ u = w := by
  have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (SimpleGraph.mem_neighborFinset G x u).mpr hxy
    · exact (SimpleGraph.mem_neighborFinset G x u).mpr hxz
  have hcard : (G.neighborFinset x \ ({y, z} : Finset V)).card = 1 := by
    rw [card_sdiff hsub, card_pair hyz, G.card_neighborFinset_eq_degree, hg.degree_eq]
  obtain ⟨w, hw⟩ := card_eq_one.mp hcard
  have hw_mem : w ∈ G.neighborFinset x \ ({y, z} : Finset V) := by
    rw [hw]
    exact mem_singleton_self w
  rw [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, not_or] at hw_mem
  rcases hw_mem with ⟨hxw, hwy, hwz⟩
  refine ⟨w, hxw, (G.ne_of_adj hxw).symm, hwy, hwz, ?_⟩
  intro u hxu
  by_cases huy : u = y
  · exact Or.inl huy
  · by_cases huz : u = z
    · exact Or.inr (Or.inl huz)
    · right
      right
      have hu_mem : u ∈ G.neighborFinset x \ ({y, z} : Finset V) := by
        rw [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, not_or]
        exact ⟨hxu, huy, huz⟩
      rw [hw, mem_singleton] at hu_mem
      exact hu_mem

/-- A cubic graph with no square and a cut limit of four between vertex pairs has no triangle. -/
theorem no_triangle_of_cut {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3)
    (h4g : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (hfour : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False) :
    ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False := by
  intro a b c hab hbc hca
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hca_ne : c ≠ a := G.ne_of_adj hca
  obtain ⟨a', haa', ha'a, ha'b, ha'c, ha_all⟩ :=
    cubic_neighbor_partition hg hab hca.symm hbc_ne
  obtain ⟨b', hbb', hb'b, hb'a, hb'c, hb_all⟩ :=
    cubic_neighbor_partition hg hab.symm hbc hca_ne.symm
  obtain ⟨c', hcc', hc'c, hc'a, hc'b, hc_all⟩ :=
    cubic_neighbor_partition hg hca hbc.symm hab_ne
  have ha'b' : a' ≠ b' := by
    intro hEq
    exact hfour a a' b c haa' (hEq ▸ hbb'.symm) hbc hca hab_ne ha'c
  let z : V → Bool := fun v => decide (v = a ∨ v = b ∨ v = c)
  have htrue : ∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v :=
    ⟨a, b, by simp [z], by simp [z], hab_ne⟩
  have hfalse : ∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v :=
    ⟨a', b', by simp [z, ha'a, ha'b, ha'c], by simp [z, hb'a, hb'b, hb'c], ha'b'⟩
  have hcut : 4 ≤ (univ.filter fun e : ↥G.edgeSet =>
      ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card :=
    h4g z htrue hfalse
  let ea : ↥G.edgeSet := ⟨s(a, a'), G.mem_edgeSet.mpr haa'⟩
  let eb : ↥G.edgeSet := ⟨s(b, b'), G.mem_edgeSet.mpr hbb'⟩
  let ec : ↥G.edgeSet := ⟨s(c, c'), G.mem_edgeSet.mpr hcc'⟩
  have hsub : (univ.filter fun e : ↥G.edgeSet =>
      ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v) ⊆ ({ea, eb, ec} : Finset ↥G.edgeSet) := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    rcases he with ⟨u, v, huv, hne⟩
    have hadj : G.Adj u v := G.mem_edgeSet.mp (huv ▸ e.2)
    have hdir : ∀ x y : V, e.1 = s(x, y) → G.Adj x y → z x = true → z y = false →
        e ∈ ({ea, eb, ec} : Finset ↥G.edgeSet) := by
      intro x y hxy hxy_adj hzx hzy
      have hx : x = a ∨ x = b ∨ x = c := by
        simpa [z] using hzx
      have hy : y ≠ a ∧ y ≠ b ∧ y ≠ c := by
        simpa [z, not_or] using hzy
      rcases hx with rfl | rfl | rfl
      · rcases ha_all y hxy_adj with rfl | rfl | rfl
        · exact absurd rfl hy.2.1
        · exact absurd rfl hy.2.2
        · have heq : e = ea := Subtype.ext hxy
          simp [heq]
      · rcases hb_all y hxy_adj with rfl | rfl | rfl
        · exact absurd rfl hy.1
        · exact absurd rfl hy.2.2
        · have heq : e = eb := Subtype.ext hxy
          simp [heq]
      · rcases hc_all y hxy_adj with rfl | rfl | rfl
        · exact absurd rfl hy.1
        · exact absurd rfl hy.2.1
        · have heq : e = ec := Subtype.ext hxy
          simp [heq]
    cases hzu : z u <;> cases hzv : z v
    · exact absurd (hzu.trans hzv.symm) hne
    · exact hdir v u (huv.trans Sym2.eq_swap) hadj.symm hzv hzu
    · exact hdir u v huv hadj hzu hzv
    · exact absurd (hzu.trans hzv.symm) hne
  have hle : (univ.filter fun e : ↥G.edgeSet =>
      ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card ≤ 3 := by
    calc
      (univ.filter fun e : ↥G.edgeSet =>
          ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card
          ≤ ({ea, eb, ec} : Finset ↥G.edgeSet).card := card_le_card hsub
      _ ≤ ({eb, ec} : Finset ↥G.edgeSet).card + 1 := card_insert_le ea {eb, ec}
      _ ≤ ({ec} : Finset ↥G.edgeSet).card + 1 + 1 := Nat.add_le_add_right (card_insert_le eb {ec}) 1
      _ = 3 := by simp
  omega

#print axioms no_triangle_of_cut

private theorem three_le_cut_of_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3) (z : V → Bool) (x : V)
    (hx : ∀ w : V, w ≠ x → z w ≠ z x) :
    3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card := by
  let f : {w : V // w ∈ G.neighborFinset x} → ↥G.edgeSet := fun w =>
    ⟨s(x, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset x w.1).mp w.2)⟩
  have hfinj : Function.Injective f := by
    intro w₁ w₂ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h12⟩ | ⟨hxw, _⟩
    · exact Subtype.ext h12
    · exact absurd hxw (G.ne_of_adj ((G.mem_neighborFinset x w₂.1).mp w₂.2))
  calc
    3 = (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree, hg x]
    _ = (G.neighborFinset x).attach.card := Finset.card_attach.symm
    _ = ((G.neighborFinset x).attach.image f).card :=
      (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card := by
      refine Finset.card_le_card fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩
      have hadj : G.Adj x w.1 := (G.mem_neighborFinset x w.1).mp w.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x, w.1, rfl, (hx w.1 (G.ne_of_adj hadj).symm).symm⟩

/-- A cut limit of four on non-singleton splits of a 3-regular graph gives a cut limit of three on all nonconstant maps. -/
theorem three_of_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3)
    (h4g : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card) :
    ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card := by
  intro z ⟨a, b, hab⟩
  have hside : ∀ c : Bool, ∃ x : V, z x = c := by
    intro c
    cases ha : z a <;> cases hb : z b <;> cases c
    · exact absurd (ha.trans hb.symm) hab
    · exact absurd (ha.trans hb.symm) hab
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
    · exact ⟨b, hb⟩
    · exact ⟨a, ha⟩
    · exact absurd (ha.trans hb.symm) hab
    · exact absurd (ha.trans hb.symm) hab
  by_cases ht : ∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v
  · by_cases hf : ∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v
    · exact Nat.le_of_succ_le (h4g z ht hf)
    · rcases hside false with ⟨x, hx⟩
      refine three_le_cut_of_unique hg z x fun w hw hzw => hf ⟨x, w, hx, ?_, hw.symm⟩
      rwa [hx] at hzw
  · rcases hside true with ⟨x, hx⟩
    refine three_le_cut_of_unique hg z x fun w hw hzw => ht ⟨x, w, hx, ?_, hw.symm⟩
    rwa [hx] at hzw

#print axioms three_of_four

end
end CutParityLaw.Triangles
