import CycleMidpoint.Connectivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.ByContra

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

/-- Each edge has a disjoint contractible edge. -/
def FixedEdgeAvoidance (g : V → V → Prop) : Prop :=
  ∀ ⦃a b⦄, g a b →
    ∃ x y, Contractible g x y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b

lemma exists_neighbor
    (hsymm : Symmetric g)
    (hcard : 2 ≤ Fintype.card V)
    (hthree : ThreeConnected g)
    (a : V) :
    ∃ b, g a b := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b, hba⟩ := exists_ne a
  apply Classical.byContradiction
  intro ha
  push_neg at ha
  let f : V → Bool := fun u ↦ decide (u = a)
  have hedge : ∀ u ∉ (∅ : Finset V), ∀ v ∉ (∅ : Finset V), g u v → f u = f v := by
    intro u _ v _ huv
    by_cases hua : u = a
    · subst u
      exact (ha v huv).elim
    by_cases hva : v = a
    · subst v
      exact (ha u (hsymm huv)).elim
    · simp [f, hua, hva]
  have hconstant := hthree ∅ (by simp) f hedge a (by simp) b (by simp)
  simp [f, hba, Ne.symm hba] at hconstant

/-- After deletion of at most two vertices, each remaining vertex has a remaining neighbor. -/
lemma exists_neighbor_away
    (hsymm : Symmetric g)
    (hcard : 5 ≤ Fintype.card V)
    (hthree : ThreeConnected g)
    (D : Finset V) (hDcard : D.card ≤ 2)
    (a : V) (haD : a ∉ D) :
    ∃ b ∉ D, g a b := by
  have hsmall : (insert a D).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    have hinsert : (insert a D).card ≤ D.card + 1 := Finset.card_insert_le a D
    omega
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_not_mem_of_card_lt_card hsmall
  have hbD : b ∉ D := by
    intro hbD
    exact hb (Finset.mem_insert_of_mem hbD)
  have hba : b ≠ a := by
    intro hba
    exact hb (hba ▸ Finset.mem_insert_self a D)
  apply Classical.byContradiction
  intro ha
  push_neg at ha
  let f : V → Bool := fun u ↦ decide (u = a)
  have hedge : ∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v := by
    intro u hu v hv huv
    by_cases hua : u = a
    · subst u
      exact (ha v hv huv).elim
    by_cases hva : v = a
    · subst v
      exact (ha u hu (hsymm huv)).elim
    · simp [f, hua, hva]
  have hconstant := hthree D hDcard f hedge a haD b hbD
  simp [f, hba, Ne.symm hba] at hconstant

/-- A fixed-edge theorem implies avoidance of a protected clique of size at most two. -/
theorem exists_contractible_avoiding_clique_of_fixed_edge
    (hsymm : Symmetric g)
    (hcard : 5 ≤ Fintype.card V)
    (hthree : ThreeConnected g)
    (hfixed : FixedEdgeAvoidance g)
    (S : Finset V)
    (hScard : S.card ≤ 2)
    (hSclique : Clique g S) :
    ∃ x y, x ∉ S ∧ y ∉ S ∧ Contractible g x y := by
  by_cases htwo : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htwo
    have gab : g a b := hSclique (by simp) (by simp) hab
    obtain ⟨x, y, hxy, hxa, hxb, hya, hyb⟩ := hfixed gab
    exact ⟨x, y, by simp [hxa, hxb], by simp [hya, hyb], hxy⟩
  have hSone : S.card ≤ 1 := by omega
  by_cases hSempty : S = ∅
  · have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let a : V := Classical.choice hnonempty
    obtain ⟨b, hab⟩ := exists_neighbor hsymm (by omega) hthree a
    obtain ⟨x, y, hxy, -, -, -, -⟩ := hfixed hab
    exact ⟨x, y, by simp [hSempty], by simp [hSempty], hxy⟩
  obtain ⟨a, haS⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
  obtain ⟨b, hab⟩ := exists_neighbor hsymm (by omega) hthree a
  obtain ⟨x, y, hxy, hxa, -, hya, -⟩ := hfixed hab
  have hxS : x ∉ S := by
    intro hx
    exact hxa (Finset.card_le_one.mp hSone x hx a haS)
  have hyS : y ∉ S := by
    intro hy
    exact hya (Finset.card_le_one.mp hSone y hy a haS)
  exact ⟨x, y, hxS, hyS, hxy⟩

/-- The reduction in the expanded interface requested by the application. -/
theorem exists_adjacent_pair_avoiding_clique_of_fixed_edge
    (hsymm : Symmetric g)
    (hcard : 5 ≤ Fintype.card V)
    (hthree : ThreeConnected g)
    (hfixed : FixedEdgeAvoidance g)
    (S : Finset V)
    (hScard : S.card ≤ 2)
    (hSclique : Clique g S) :
    ∃ x y,
      x ∉ S ∧ y ∉ S ∧ g x y ∧
        ∀ z : V, ConnectedAway g {x, y, z} := by
  obtain ⟨x, y, hxS, hyS, hxy, hall⟩ :=
    exists_contractible_avoiding_clique_of_fixed_edge
      hsymm hcard hthree hfixed S hScard hSclique
  exact ⟨x, y, hxS, hyS, hxy, hall⟩

end CycleMidpoint
