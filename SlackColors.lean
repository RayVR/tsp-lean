import FractionalCuts
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace FractionalCuts

open Finset

noncomputable def innerEdges {V : Type*} [Fintype V] [LinearOrder V]
    (x : V → V → ℝ) (U : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e =>
    e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 < e.2 ∧ 0 < x e.1 e.2

private def supportOn {V : Type*} [Fintype V] [LinearOrder V]
    (x : V → V → ℝ) (U : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => a ∈ U ∧ b ∈ U ∧ 0 < x a b

noncomputable local instance supportAdjDecidable {V : Type*} [Fintype V]
    [LinearOrder V] (x : V → V → ℝ) (U : Finset V) :
    DecidableRel (supportOn x U).Adj := Classical.decRel _

private theorem supportOn_adj {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (U : Finset V) (a b : V) :
    (supportOn x U).Adj a b ↔
      a ≠ b ∧ a ∈ U ∧ b ∈ U ∧ 0 < x a b := by
  rw [supportOn, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hab | hba⟩
    · exact ⟨hne, hab⟩
    · exact ⟨hne, hba.2.1, hba.1, by simpa [hx.symm a b] using hba.2.2⟩
  · rintro ⟨hne, ha, hb, hp⟩
    exact ⟨hne, Or.inl ⟨ha, hb, hp⟩⟩

private theorem innerEdges_card_eq_edges {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (U : Finset V) :
    (innerEdges x U).card = (supportOn x U).edgeFinset.card := by
  classical
  apply Finset.card_bij (fun e _ => s(e.1, e.2))
  · intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    have h := Finset.mem_filter.mp he
    exact (supportOn_adj hx U e.1 e.2).2
      ⟨ne_of_lt h.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp ha).2.2.2.1
    have hb' := (Finset.mem_filter.mp hb).2.2.2.1
    rcases Sym2.eq_iff.mp heq with h | h
    · exact Prod.ext h.1 h.2
    · have hback : a.2 < a.1 := by simpa [h.1, h.2] using hb'
      exact False.elim (lt_asymm ha' hback)
  · intro e he
    refine Sym2.inductionOn e ?_ he
    intro a b hab
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hab
    have h := (supportOn_adj hx U a b).1 hab
    rcases lt_or_gt_of_ne h.1 with hablt | hbalt
    · refine ⟨(a, b), ?_, rfl⟩
      simp [innerEdges, h.2.1, h.2.2.1, hablt, h.2.2.2]
    · refine ⟨(b, a), ?_, ?_⟩
      · simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h.2.2.1, h.2.1, hbalt, by
          rw [← hx.symm a b]
          exact h.2.2.2⟩
      · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

private theorem exists_support_degree_lt_four {V : Type*} [Fintype V]
    [LinearOrder V] {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hedges : ∀ U : Finset V, U.Nonempty → (innerEdges x U).card < 2 * U.card)
    {U : Finset V} (hU : U.Nonempty) :
    ∃ v ∈ U, (supportOn x U).degree v < 4 := by
  classical
  have hedge : (supportOn x U).edgeFinset.card < 2 * U.card := by
    rw [← innerEdges_card_eq_edges hx U]
    exact hedges U hU
  have hsum : (∑ v, (supportOn x U).degree v) <
      ∑ v, if v ∈ U then 4 else 0 := by
    calc
      (∑ v, (supportOn x U).degree v) =
          2 * (supportOn x U).edgeFinset.card :=
        (supportOn x U).sum_degrees_eq_twice_card_edges
      _ < 4 * U.card := by omega
      _ = ∑ v, if v ∈ U then 4 else 0 := by
        simp [Finset.sum_ite_mem, Nat.mul_comm]
  obtain ⟨v, _, hv⟩ := Finset.exists_lt_of_sum_lt hsum
  have hvU : v ∈ U := by
    by_cases h : v ∈ U
    · exact h
    · simp [h] at hv
  exact ⟨v, hvU, by simpa [hvU] using hv⟩

theorem exists_four_coloring {V : Type*} [Fintype V] [LinearOrder V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hedges : ∀ U : Finset V, U.Nonempty → (innerEdges x U).card < 2 * U.card) :
    ∃ f : V → Fin 4, ∀ a b, 0 < x a b → f a ≠ f b := by
  classical
  have color_set : ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      ∃ f : V → Fin 4, ∀ a ∈ U, ∀ b ∈ U, 0 < x a b → f a ≠ f b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro U hcard
        by_cases hU : U.Nonempty
        · obtain ⟨v, hvU, hvdeg⟩ := exists_support_degree_lt_four hx hedges hU
          let G := supportOn x U
          have herase : (U.erase v).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hvU
          obtain ⟨f, hf⟩ := ih (U.erase v).card herase (U.erase v) rfl
          let used : Finset (Fin 4) := (G.neighborFinset v).image f
          have hused : used.card < 4 := lt_of_le_of_lt Finset.card_image_le (by
            simpa [G, SimpleGraph.card_neighborFinset_eq_degree] using hvdeg)
          have hfree : ∃ c : Fin 4, c ∉ used := by
            apply Classical.byContradiction
            intro hnone
            have hall : used = Finset.univ := Finset.eq_univ_of_forall fun c =>
              Classical.byContradiction fun hc => hnone ⟨c, hc⟩
            rw [hall] at hused
            simp at hused
          obtain ⟨c, hc⟩ := hfree
          refine ⟨fun a => if a = v then c else f a, ?_⟩
          intro a ha b hb hab
          by_cases hav : a = v
          · subst a
            have hbv : b ≠ v := by
              intro h
              subst b
              rw [hx.diag_zero v] at hab
              exact lt_irrefl 0 hab
            simp only [if_pos, hbv, if_false]
            intro heq
            apply hc
            change c ∈ (G.neighborFinset v).image f
            rw [Finset.mem_image]
            exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).2
              ((supportOn_adj hx U v b).2 ⟨hbv.symm, hvU, hb, hab⟩), heq.symm⟩
          · by_cases hbv : b = v
            · subst b
              simp only [hav, if_false, if_pos]
              intro heq
              apply hc
              change c ∈ (G.neighborFinset v).image f
              rw [Finset.mem_image]
              exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).2
                ((supportOn_adj hx U v a).2
                  ⟨Ne.symm hav, hvU, ha, by simpa [hx.symm v a] using hab⟩), heq⟩
            · simp only [hav, hbv, if_false]
              apply hf a (Finset.mem_erase.mpr ⟨hav, ha⟩)
                b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
        · refine ⟨fun _ => 0, ?_⟩
          intro a ha
          exact False.elim (hU ⟨a, ha⟩)
  obtain ⟨f, hf⟩ := color_set (Fintype.card V) Finset.univ (by simp)
  exact ⟨f, fun a b hab => hf a (by simp) b (by simp) hab⟩

#print axioms exists_four_coloring

end FractionalCuts
