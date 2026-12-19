import BipartiteQuotient
import ColorRule
import BipartitePins
import TerminalRatio

/-!
# Metric bounds from bipartite quotients

A `BipartiteQuotient` gives `LongCuts` and a port map.
Thus, it obeys `TerminalCutRule`.
One root with a `BipartiteQuotient` partition into `Chosen` children gives the metric bound of `4 / 3`.
A `Chosen` complement or a partition with `BipartiteQuotient` or `HasCubicQuotient` at each root gives the smaller finite bound.
Each 4-regular bipartite graph with the long-cut bound obeys this condition from the singleton partition at each root.
-/

namespace CutParityLaw

open Finset FractionalCuts TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A `BipartiteQuotient` gives a `TerminalCutRule` with the identity port permutation. -/
theorem BipartiteQuotient.terminalCutRule {T : Finset V} {P : Finpartition T}
    (h : BipartiteQuotient x P) : TerminalCutRule x P := by
  intro B _ u e hq hu hreg
  letI : DecidableEq B := Classical.decEq B
  haveI : Nonempty P.parts := ⟨(u 0).1⟩
  obtain ⟨hlong, f, hf, he⟩ := h.ports u e hq hu
  obtain ⟨κ, hκr, hκe⟩ := bipartite_colors hu f hf he
  exact ⟨Equiv.refl (Fin 4), color_rule hu hreg hlong κ hκr hκe⟩

/-- One root with a `BipartiteQuotient` partition into `Chosen` children gives the metric bound of `4 / 3`. -/
theorem bipartite_terminal_root_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (o : V) (P : Finpartition (univ.erase o))
    (hchild : ∀ A ∈ P.parts, Chosen x A)
    (hb : BipartiteQuotient x P)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3) * objective c x :=
  terminal_root_ratio hx hh o (Or.inr ⟨P, hchild, hb.terminalCutRule⟩) r c hsym hz ht

/-- A `Chosen` complement or a `BipartiteQuotient` or `HasCubicQuotient` partition into `Chosen` children at each root gives the finite metric bound. -/
theorem bipartite_cubic_terminal_all_roots_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hall : ∀ o : V, Chosen x (univ.erase o) ∨
      ∃ P : Finpartition (univ.erase o),
        (∀ A ∈ P.parts, Chosen x A) ∧ (BipartiteQuotient x P ∨ HasCubicQuotient x P))
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x :=
  terminal_all_roots_ratio hx hh
    (fun o => (hall o).imp_right fun ⟨P, hchild, hq⟩ =>
      ⟨P, hchild, hq.elim (fun h => h.terminalCutRule) (fun h => h.terminalCutRule)⟩)
    r c hsym hz ht

/-- Half-integral point of a simple graph, with weight `1 / 2` on each edge. -/
def halfGraphPoint (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  if G.Adj u v then (1 / 2 : ℝ) else 0

/-- The cut weight of `halfGraphPoint G` is equal to half the number of cut edges of `G`. -/
theorem halfGraphPoint_cutWeight {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    cutWeight (halfGraphPoint G) S =
      (((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) / 2 := by
  unfold cutWeight
  rw [crossWeight_eq_sum_product]
  simp only [halfGraphPoint, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  ring

private theorem halfGraphPoint_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (v : V) :
    degree (halfGraphPoint G) v = 2 := by
  unfold degree cutWeight crossWeight halfGraphPoint
  rw [sum_singleton]
  have hsum :
      (∑ w ∈ ({v} : Finset V)ᶜ, if G.Adj v w then (1 / 2 : ℝ) else 0) =
        ∑ _w ∈ G.neighborFinset v, (1 / 2 : ℝ) := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [mem_filter, mem_compl, mem_singleton, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [hsum, sum_const, nsmul_eq_mul]
  have hcard : (G.neighborFinset v).card = 4 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v
  rw [hcard]
  norm_num

/-- A 4-regular simple graph with the long-cut bound gives a `SubtourFeasible` half-integral point. -/
theorem halfGraphPoint_subtourFeasible {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      6 ≤ cutWeight (halfGraphPoint G) S ∨
      (S.card : ℝ) < cutWeight (halfGraphPoint G) S ∨
      (Sᶜ.card : ℝ) < cutWeight (halfGraphPoint G) S) :
    SubtourFeasible (halfGraphPoint G) := by
  have hsym : ∀ u v, halfGraphPoint G u v = halfGraphPoint G v u := fun u v => by
    simp [halfGraphPoint, G.adj_comm]
  refine ⟨hsym, fun v => by simp [halfGraphPoint, G.loopless],
    fun u v => by unfold halfGraphPoint; split_ifs <;> norm_num,
    halfGraphPoint_degree hreg, ?_⟩
  intro U hUne hUuniv
  have hUpos : 0 < U.card := card_pos.mpr hUne
  have hUcpos : 0 < Uᶜ.card := by
    refine card_pos.mpr ?_
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hUuniv (by rw [← compl_compl U, h, compl_empty])
  by_cases h1 : U.card = 1
  · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
    exact le_of_eq (halfGraphPoint_degree hreg v).symm
  · by_cases h1c : Uᶜ.card = 1
    · obtain ⟨v, hv⟩ := card_eq_one.mp h1c
      rw [← cutWeight_compl hsym, hv]
      exact le_of_eq (halfGraphPoint_degree hreg v).symm
    · have hU2 : 2 ≤ U.card := by omega
      have hUc2 : 2 ≤ Uᶜ.card := by omega
      rcases hlong U hU2 hUc2 with h6 | hS | hSc
      · linarith
      · have hU2R : (2 : ℝ) ≤ U.card := by exact_mod_cast hU2
        linarith
      · have hUc2R : (2 : ℝ) ≤ Uᶜ.card := by exact_mod_cast hUc2
        linarith

private def singletonPartition (T : Finset V) : Finpartition T where
  parts := T.image fun v => ({v} : Finset V)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨u, _, rfl⟩ := mem_image.mp hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hB
    exact disjoint_singleton.mpr fun huv => hAB (by rw [huv])
  sup_parts := by
    rw [sup_eq_biUnion]
    ext v
    simp
  not_bot_mem := by
    intro h
    obtain ⟨v, _, hv⟩ := mem_image.mp h
    exact singleton_ne_empty v hv

private theorem singletonPartition_bipartiteQuotient {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hbip : ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      6 ≤ cutWeight (halfGraphPoint G) S ∨
      (S.card : ℝ) < cutWeight (halfGraphPoint G) S ∨
      (Sᶜ.card : ℝ) < cutWeight (halfGraphPoint G) S)
    (o : V) :
    BipartiteQuotient (halfGraphPoint G) (singletonPartition (univ.erase o)) := by
  let P := singletonPartition (univ.erase o)
  have hx : SubtourFeasible (halfGraphPoint G) := halfGraphPoint_subtourFeasible hreg hlong
  have hPcard : P.parts.card = (univ.erase o).card :=
    card_image_of_injective _ fun u v h => singleton_inj.mp h
  have hVpos : 1 ≤ Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
    omega
  have hPcardV : P.parts.card + 1 = Fintype.card V := by
    rw [hPcard, card_erase_of_mem (mem_univ o), card_univ]
    omega
  let toPart (v : V) (hv : v ∈ univ.erase o) : P.parts :=
    ⟨{v}, mem_image.mpr ⟨v, hv, rfl⟩⟩
  have hmem_sel (z : P.parts → Bool) (v : V) (hv : v ∈ univ.erase o) :
      v ∈ (selected P z).biUnion id ↔ z (toPart v hv) = true := by
    rw [selected_union_mem P z ⟨v, hv⟩]
    have hcell : cell P ⟨v, hv⟩ = toPart v hv := (cell_eq P).mpr (mem_singleton_self v)
    rw [hcell]
  refine ⟨?_, ?_⟩
  · obtain ⟨col, hcol⟩ := hbip
    let side : V → Bool := fun v => xor (col v) (col o)
    have hside_o : side o = false := by simp [side]
    have hside_adj : ∀ u v, G.Adj u v → side u ≠ side v := by
      intro u v huv
      have hne := hcol u v huv
      cases hcu : col u <;> cases hcv : col v <;> cases hco : col o <;>
        simp [side, hcu, hcv, hco] at hne ⊢
    let f : P.parts → Bool := fun i => decide (∃ v ∈ i.val, side v = true)
    let L : Finset V := univ.filter fun v => side v = true
    have hsel_eq : (selected P f).biUnion id = L := by
      ext v
      by_cases hvo : v = o
      · subst hvo
        have hnot : v ∉ (selected P f).biUnion id := fun hv =>
          (mem_erase.mp (selected_union_sub P f hv)).1 rfl
        simp [L, hnot, hside_o]
      · have hv : v ∈ univ.erase o := mem_erase.mpr ⟨hvo, mem_univ v⟩
        rw [hmem_sel f v hv]
        simp [f, toPart, L]
    have hcrossL : crossWeight (halfGraphPoint G) L L = 0 := by
      refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
      have hsu : side u = true := (mem_filter.mp hu).2
      have hsv : side v = true := (mem_filter.mp hv).2
      have hnadj : ¬ G.Adj u v := fun hadj => hside_adj u v hadj (hsu.trans hsv.symm)
      simp [halfGraphPoint, hnadj]
    have hcrossLc : crossWeight (halfGraphPoint G) Lᶜ Lᶜ = 0 := by
      refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
      have hsu : side u = false := Bool.eq_false_iff.mpr fun h =>
        (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, h⟩)
      have hsv : side v = false := Bool.eq_false_iff.mpr fun h =>
        (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ v, h⟩)
      have hnadj : ¬ G.Adj u v := fun hadj => hside_adj u v hadj (hsu.trans hsv.symm)
      simp [halfGraphPoint, hnadj]
    have hcutL : cutWeight (halfGraphPoint G) L = 2 * (L.card : ℝ) := by
      rw [cutWeight_eq_two_mul_card_sub hx.row_sum L, hcrossL, sub_zero]
    have hcutLc : cutWeight (halfGraphPoint G) Lᶜ = 2 * (Lᶜ.card : ℝ) := by
      rw [cutWeight_eq_two_mul_card_sub hx.row_sum Lᶜ, hcrossLc, sub_zero]
    have hcard_eq : (L.card : ℝ) = (Lᶜ.card : ℝ) := by
      have hcompl := cutWeight_compl hx.symm L
      linarith
    have hcard_sum : (L.card : ℝ) + (Lᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast card_add_card_compl L
    refine ⟨f, ?_⟩
    rw [hsel_eq, hcutL]
    have hPcardR : (P.parts.card : ℝ) + 1 = (Fintype.card V : ℝ) := by
      exact_mod_cast hPcardV
    linarith
  · intro z hz
    let S : Finset V := (selected P z).biUnion id
    have hSsub : S ⊆ univ.erase o := selected_union_sub P z
    have hcard_true : S.card = (univ.filter fun i : P.parts => z i = true).card := by
      refine card_bij (fun v hv => toPart v (hSsub hv)) ?_ ?_ ?_
      · intro v hv
        exact mem_filter.mpr ⟨mem_univ _, (hmem_sel z v (hSsub hv)).mp hv⟩
      · intro u hu v hv heq
        exact singleton_inj.mp (congrArg Subtype.val heq)
      · intro i hi
        obtain ⟨v, hv, hval⟩ := mem_image.mp i.property
        have hi_eq : toPart v hv = i := Subtype.ext hval
        have hztrue : z (toPart v hv) = true := hi_eq.symm ▸ (mem_filter.mp hi).2
        exact ⟨v, (hmem_sel z v hv).mpr hztrue, hi_eq⟩
    have hpart_split :
        (univ.filter fun i : P.parts => z i = true).card +
          (univ.filter fun i : P.parts => z i = false).card = P.parts.card := by
      rw [← card_union_of_disjoint]
      · convert card_univ (α := P.parts) using 2
        · ext i
          cases z i <;> simp
        · exact (Fintype.card_coe P.parts).symm
      · rw [disjoint_filter]
        intro i _ h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
    have hcard_false : Sᶜ.card = (univ.filter fun i : P.parts => z i = false).card + 1 := by
      have htot := card_add_card_compl S
      omega
    obtain ⟨i₁, i₂, hne⟩ := hz
    have htrue_pos : 1 ≤ (univ.filter fun i : P.parts => z i = true).card := by
      cases h1 : z i₁ <;> cases h2 : z i₂
      · exact (hne (h1.trans h2.symm)).elim
      · exact card_pos.mpr ⟨i₂, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
      · exact card_pos.mpr ⟨i₁, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · exact (hne (h1.trans h2.symm)).elim
    have hfalse_pos : 1 ≤ (univ.filter fun i : P.parts => z i = false).card := by
      cases h1 : z i₁ <;> cases h2 : z i₂
      · exact (hne (h1.trans h2.symm)).elim
      · exact card_pos.mpr ⟨i₁, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · exact card_pos.mpr ⟨i₂, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
      · exact (hne (h1.trans h2.symm)).elim
    have hSc2 : 2 ≤ Sᶜ.card := by omega
    by_cases hS1 : S.card = 1
    · right
      left
      obtain ⟨v, hv⟩ := card_eq_one.mp hS1
      have hcut : cutWeight (halfGraphPoint G) S = 2 := by
        rw [hv]
        exact halfGraphPoint_degree hreg v
      rw [← hcard_true, hS1, hcut]
      norm_num
    · have hS2 : 2 ≤ S.card := by omega
      rcases hlong S hS2 hSc2 with h6 | hS | hSc
      · exact Or.inl h6
      · right
        left
        rwa [← hcard_true]
      · right
        right
        have hScR : ((univ.filter fun i : P.parts => z i = false).card : ℝ) + 1 =
            (Sᶜ.card : ℝ) := by
          exact_mod_cast hcard_false.symm
        rwa [hScR]

/-- A 4-regular bipartite graph with the long-cut bound obeys the finite metric tour bound on its half-integral point. -/
theorem bipartite_four_regular_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hbip : ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      6 ≤ cutWeight (halfGraphPoint G) S ∨
      (S.card : ℝ) < cutWeight (halfGraphPoint G) S ∨
      (Sᶜ.card : ℝ) < cutWeight (halfGraphPoint G) S)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c (halfGraphPoint G) := by
  have hx : SubtourFeasible (halfGraphPoint G) := halfGraphPoint_subtourFeasible hreg hlong
  have hh : ∀ i j, ∃ m : ℕ, 2 * halfGraphPoint G i j = (m : ℝ) := fun i j => by
    unfold halfGraphPoint
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  refine bipartite_cubic_terminal_all_roots_ratio hx hh (fun o => Or.inr ?_) r c hsym hz ht
  refine ⟨singletonPartition (univ.erase o), ?_,
    Or.inl (singletonPartition_bipartiteQuotient hreg hbip hlong o)⟩
  intro A hA
  obtain ⟨v, _, rfl⟩ := mem_image.mp hA
  exact Chosen.single v

/-- A 4-regular bipartite graph with the edge-count long-cut bound obeys the finite metric tour bound on its half-integral point. -/
theorem bipartite_four_regular_graph_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hbip : ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c (halfGraphPoint G) := by
  refine bipartite_four_regular_ratio hreg hbip ?_ r c hsym hz ht
  intro S hS hSc
  rw [halfGraphPoint_cutWeight]
  rcases hlong S hS hSc with h12 | hSlt | hSclt
  · left
    have hR : (12 : ℝ) ≤ (((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
      exact_mod_cast h12
    linarith
  · right
    left
    have hR : 2 * (S.card : ℝ) < (((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
      exact_mod_cast hSlt
    linarith
  · right
    right
    have hR : 2 * (Sᶜ.card : ℝ) < (((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
      exact_mod_cast hSclt
    linarith

#print axioms BipartiteQuotient.terminalCutRule
#print axioms bipartite_terminal_root_ratio
#print axioms bipartite_cubic_terminal_all_roots_ratio
#print axioms halfGraphPoint_cutWeight
#print axioms halfGraphPoint_subtourFeasible
#print axioms bipartite_four_regular_ratio
#print axioms bipartite_four_regular_graph_ratio

end
end CutParityLaw
