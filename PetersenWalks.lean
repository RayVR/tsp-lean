import PetersenShort
import PetersenSplits
import ListPortBudget
import WalkBudgetTours
import RailQuotient
import SplitExpansion

/-!
# The exact walk budget on Petersen expansions

For even multiplicity, the six perfect matchings suffice.
For odd multiplicity, a path of length at most that multiplicity is necessary and sufficient.
-/

namespace Petersen

open Finset FractionalCuts RailBridge.Subdivision

theorem port_threshold (L : Edge → ℕ) (hL : ∀ i, 1 ≤ L i) (k : ℕ) :
    PortBudget L rotor k ↔ Even k ∨ ∃ i, L i ≤ k := by
  let r : VarCity L := ⟨0, 0⟩
  obtain ⟨x,hx,hv⟩ := variable_rail_point hL r rotor rotor_ne rotor_four
  have hs := no_two_cycle rotor_ne rotor_three
  have hp := walk_budget_iff_ports (k := k) hL rotor_ne hs hx hv
  constructor
  · intro h
    by_cases he : Even k
    · exact .inl he
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h0 => he (by simp [h0]))
    right
    by_contra! hl
    have hc := (walk_budget_iff_split hk hl rotor_ne hs rotor_four hx hv).mp (hp.mpr h)
    exact he ((split_cover_iff_even k).mp hc)
  intro h
  by_cases he : Even k
  · exact hp.mp (walk_budget_of_split (varRails_cover L)
      (by intro i; rw [varRails_length]; exact Nat.succ_le_succ (hL i)) rotor_ne hx hv
      ((split_cover_iff_even k).mpr he))
  obtain ⟨i,hi⟩ := h.resolve_left he
  exact Short.short_budget (Nat.not_even_iff_odd.mp he) L i hi

theorem variable_walk_threshold {L : Edge → ℕ} (hL : ∀ i, 1 ≤ L i) {r : VarCity L}
    {x : VarCity L → VarCity L → ℝ} (hx : SubtourFeasible x) (hv : VarValue r rotor x)
    (k : ℕ) : WalkBudget x k ↔ Even k ∨ ∃ i, L i ≤ k :=
  (walk_budget_iff_ports hL rotor_ne (no_two_cycle rotor_ne rotor_three) hx hv).trans
    (port_threshold L hL k)

#print axioms variable_walk_threshold

private theorem paths_with_minimum {V : Type} [Fintype V] (d : ℕ)
    (hn : 15 * (d + 1) ≤ Fintype.card V) :
    ∃ L : Edge → List V, (∀ i, (L i).Nodup) ∧
      (∀ i j, i ≠ j → (L i).Disjoint (L j)) ∧
      (∀ v, ∃ i, v ∈ L i) ∧ (∀ i, d + 1 ≤ (L i).length) ∧ (L 1).length = d + 1 := by
  let t := Fintype.card V - 15 * (d + 1)
  let l := fun i : Edge => (if i = 0 then t else 0) + d
  have hcard : Fintype.card (VarCity l) = Fintype.card V := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, l, sum_add_distrib, sum_const, sum_ite_eq', mem_univ,
      if_true, card_univ, smul_eq_mul, Edge]
    omega
  let f : VarCity l ≃ V := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (varRails l i).map f, fun i => (varRails_nodup l i).map f.injective,
    ?_, ?_, ?_, ?_⟩
  · intro i j hij u hu hv
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,hw,hw'⟩ := List.mem_map.mp hv
    exact varRails_disjoint l i j hij hv' (f.injective hw' ▸ hw)
  · intro v
    obtain ⟨u,rfl⟩ := f.surjective v
    obtain ⟨i,hi⟩ := varRails_cover l u
    exact ⟨i,List.mem_map_of_mem hi⟩
  · intro i
    rw [List.length_map, varRails_length]
    unfold l
    omega
  simp [l, show (1 : Edge) ≠ 0 by decide]

/-- The shortest path has the specified positive length.
Each such choice gives the same support size. -/
theorem walk_threshold {V : Type} [Fintype V] [DecidableEq V] (r : V)
    (d : ℕ) (hd : 1 ≤ d) (hn : 15 * (d + 1) ≤ Fintype.card V) :
    ∃ x, x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      (∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1) ∧
      ¬ HasStrictCycleCuts x ∧
      (univ.filter fun e : V × V => 0 < x e.1 e.2).card = 2 * (Fintype.card V + 15) ∧
      (∃ L : Edge → List V, (∀ i, (L i).Nodup) ∧
        (∀ i j, i ≠ j → (L i).Disjoint (L j)) ∧ (∀ v, ∃ i, v ∈ L i) ∧
        (∀ i, d + 1 ≤ (L i).length) ∧ (L 1).length = d + 1 ∧
        ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
          objective c x = (∑ i, RailMixture.line c (L i)) + RailBridge.portSum r L rotor c / 2) ∧
      (∀ k, WalkBudget x k ↔ Even k ∨ d ≤ k) ∧
      (∀ k, 0 < k → (Even k ∨ d ≤ k) → EqualTours r x k) := by
  obtain ⟨L, hall, hdis, hcover, hmin, h1⟩ := paths_with_minimum d hn
  have hL (i) : 2 ≤ (L i).length := (Nat.succ_le_succ hd).trans (hmin i)
  obtain ⟨x,hx,hv⟩ := RailBridge.exists_factor_point r L hall hdis hcover hL
    rotor rotor_ne rotor_four
  have hsize : 3 ≤ Fintype.card V := by omega
  have hsep := no_two_cycle rotor_ne rotor_three
  have ho (p) : ∃ m : ℕ, Odd m ∧ (rotor ^ m) p = p :=
    ⟨3, by decide, rotor_three p⟩
  obtain ⟨hext, hhalf⟩ :=
    cap_extreme r L rotor hsize (port_injective r L hall hdis hL) ho hx hv
  have hnc : ¬ HasStrictCycleCuts x :=
    RailBridge.not_cycleCuts_of_simple_caps hx hdis hL hv (by simp [Edge]) rotor_ne
      (fun {p q} e => simple_core p q (Sym2.eq_iff.mp e))
  have hcount := cap_support_count r L rotor hall hdis hL hsize hx hv rotor_ne hsep
  refine ⟨x,hext,hhalf,hnc,by simpa only [Edge, Fintype.card_fin] using hcount,
    ⟨L,hall,hdis,hcover,hmin,h1,hv⟩, ?_⟩
  suffices h : ∀ k, WalkBudget x k ↔ Even k ∨ d ≤ k from
    ⟨h, fun k hk he => ((h k).mpr he).equalTours hsize r hk⟩
  intro k
  rw [walk_budget_iff_list_ports r L hall hdis hcover hL rotor_ne hsep hx hv,
    port_threshold _ (fun i => by have := hL i; omega)]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi⟩
    have := hmin i
    omega
  exact fun h => ⟨1, by omega⟩

#print axioms walk_threshold

end Petersen
