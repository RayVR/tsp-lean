import TerminalLine
import CubicRatio
import PartSubstitution
import ChosenQuotient
import RootedMetric

/-!
# Metric bounds from terminal cut rules

A partition with a `TerminalCutRule` and `Chosen` children gives a `Terminal` graph on the parent shore.
A `CubicQuotient` obeys `TerminalCutRule` without a `ClearRoot` condition or an atomic quotient condition.
One root with this partition gives the metric bound of `4 / 3`.
A `Chosen` complement or this partition at each root gives the smaller finite bound.
-/
namespace CutParityLaw

open Finset RailBridge RailBridge.Subdivision FractionalCuts TSPRealTours
  CutParityLaw.Triangles

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- Each regular block graph with the quotient cuts of `x` on `P` has a rule at corner zero. -/
def TerminalCutRule (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  ∀ {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4)),
    QuotientCuts x P u e →
    Function.Bijective (pinList u e) →
    RegularShore (lower e) (Prod.fst ∘ u) →
    ∃ σ : Equiv.Perm (Fin 4), HasRule (u ∘ σ) e 0

/-- The complement of `o` is `Chosen`, or splits into `Chosen` children with a `TerminalCutRule`. -/
def TerminalRoot (x : V → V → ℝ) (o : V) : Prop :=
  Chosen x (univ.erase o) ∨
  ∃ P : Finpartition (univ.erase o),
    (∀ A ∈ P.parts, Chosen x A) ∧ TerminalCutRule x P

/-- The quotient cuts of `x` on `P` are equal to the mixed-vertex counts of a simple cubic graph at one root edge. -/
def HasCubicQuotient (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (G : SimpleGraph W) (_ : DecidableRel G.Adj) (r : ↥G.edgeSet),
    CubicQuotient x P G r

/-- A `CubicQuotient` gives a `TerminalCutRule`. -/
theorem CubicQuotient.terminalCutRule {T : Finset V} {P : Finpartition T}
    {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {r : ↥G.edgeSet}
    (h : CubicQuotient x P G r) : TerminalCutRule x P := by
  obtain ⟨hg, h3g, η, hcut⟩ := h
  intro B _ u e hq hu hreg
  letI : DecidableEq B := Classical.decEq B
  refine cubic_transfer_uniform hg h3g r η u e hu hreg ?_
  intro f
  have hreal :
      ((outlet (lower e) (Prod.fst ∘ u) f : ℕ) : ℝ) =
        ((2 * (univ.filter fun v : W =>
          (∃ e₀ : ↥G.edgeSet, v ∈ e₀.1 ∧ edgeColor r (f ∘ η) e₀ = false) ∧
          (∃ e₀ : ↥G.edgeSet, v ∈ e₀.1 ∧ edgeColor r (f ∘ η) e₀ = true)).card : ℕ) : ℝ) := by
    rw [hq f, hcut f]
    push_cast
    rfl
  exact_mod_cast hreal

/-- A partition with a cubic quotient gives a `TerminalCutRule`. -/
theorem HasCubicQuotient.terminalCutRule {T : Finset V} {P : Finpartition T}
    (h : HasCubicQuotient x P) : TerminalCutRule x P := by
  obtain ⟨_, _, _, _, _, _, hq⟩ := h
  exact hq.terminalCutRule

/-- A tight set with `Chosen` children and a `TerminalCutRule` gives a `Terminal` graph. -/
theorem terminal_of_cut_rule {E : Type} [Fintype E] {g : E → V × V}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : SubtourFeasible (graphPoint 4 g))
    {T : Finset V} (hT : cutWeight (graphPoint 4 g) T = 2)
    (P : Finpartition T) (hchild : ∀ A ∈ P.parts, Chosen (graphPoint 4 g) A)
    (hrule : TerminalCutRule (graphPoint 4 g) P) :
    ∃ q : Fin 4 ≃ ↥(rim g T), Terminal (core g T) (near g T ∘ q) := by
  have hTcard : (rim g T).card = 4 := (graph_tight g T).mp hT
  have hTne : T ≠ univ := by
    intro heq
    rw [heq] at hTcard
    have hemp : rim g (univ : Finset V) = ∅ := by
      ext e
      simp [mem_rim]
    rw [hemp] at hTcard
    simp at hTcard
  have hc : ∀ A : Finset V, A ⊆ T → A.Nonempty → 4 ≤ (rim g A).card := by
    intro A hsub hne
    have hAne : A ≠ univ := fun heq => hTne (subset_antisymm (subset_univ T) (heq ▸ hsub))
    have hsubtour := hx.subtour A hne hAne
    rw [graphPoint_cut, ← rim_card] at hsubtour
    norm_num at hsubtour
    exact_mod_cast (show (4 : ℝ) ≤ (rim g A).card by linarith)
  let r : Fin 4 ≃ ↥(rim g T) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hTcard])
  have hord (i : P.parts) : OrderedShore g i := (hchild i.val i.property).orderedShore hl hx
  unfold OrderedShore at hord
  choose d hd using hord
  have hparts : ∀ A ∈ P.parts, (rim g A).card = 4 := by
    intro A hA
    have heq := Fintype.card_congr (d ⟨A, hA⟩)
    rw [Fintype.card_fin, Fintype.card_coe] at heq
    exact heq.symm
  have hu := part_pins r d
  have hreg := part_regular r P hc hparts
  have hq := quotient_cuts_of_part g P r d
  obtain ⟨σ, hr⟩ := hrule (parentEnd r d) (partLink d) hq hu hreg
  exact terminal_of_rule r d hd σ hr

/-- A `TerminalRoot` gives a `Terminal` graph on the complement of the root. -/
theorem TerminalRoot.terminal {E : Type} [Fintype E] {g : E → V × V}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : SubtourFeasible (graphPoint 4 g))
    {o : V} (ho : TerminalRoot (graphPoint 4 g) o) :
    ∃ q : Fin 4 ≃ ↥(rim g (univ.erase o)),
      Terminal (core g (univ.erase o)) (near g (univ.erase o) ∘ q) := by
  rcases ho with hchosen | ⟨P, hchild, hrule⟩
  · obtain ⟨q, hq⟩ := hchosen.orderedShore hl hx
    exact ⟨q, hq.terminal⟩
  · have hT : cutWeight (graphPoint 4 g) (univ.erase o) = 2 := by
      rw [← compl_singleton, cutWeight_compl hx.symm]
      exact hx.degree_two o
    exact terminal_of_cut_rule hl hx hT P hchild hrule

private theorem subtourFeasible_nontrivial (hx : SubtourFeasible x) (v : V) :
    Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hcompl : ({v} : Finset V)ᶜ = ∅ := by
    ext w
    simp [Subsingleton.elim w v]
  have hd := hx.degree_two v
  simp [degree, cutWeight, crossWeight, hcompl] at hd

private theorem half_integral_graph (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) :
    ∃ (E : Type) (_ : Fintype E) (g : E → V × V),
      x = graphPoint 4 g ∧ ∀ e, (g e).1 ≠ (g e).2 := by
  have hscale (i j) : ∃ m : ℕ, ((4 : ℕ) : ℝ) * x i j = 2 * (m : ℝ) := by
    obtain ⟨m, hm⟩ := hh i j
    exact ⟨m, by push_cast; linarith⟩
  obtain ⟨E, _, g, hl, _, _, rfl⟩ := graph_representation hx 4 (by decide) hscale
  exact ⟨E, _, g, rfl, hl⟩

/-- One `TerminalRoot` gives the metric bound of `4 / 3`. -/
theorem terminal_root_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (o : V) (ho : TerminalRoot x o)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3) * objective c x := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx r
  obtain ⟨E, _, g, rfl, hl⟩ := half_integral_graph hx hh
  obtain ⟨l, htour, hm⟩ :=
    terminal_rooted_four_thirds g hl o (ho.terminal hl hx) r c hsym hz ht
  have hnonneg : ∀ i j, 0 ≤ c i j := fun i j => by
    linarith [ht i j i, hsym j i, hz i]
  have hsum : 0 ≤ ∑ e, if (g e).1 = o ∨ (g e).2 = o then c (g e).1 (g e).2 else 0 :=
    sum_nonneg fun e _ => by split_ifs <;> [exact hnonneg _ _; exact le_rfl]
  exact ⟨l, htour, hm.trans (by linarith)⟩

/-- A `TerminalRoot` at each root gives the metric bound for each finite order. -/
theorem terminal_all_roots_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hall : ∀ o : V, TerminalRoot x o)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx r
  obtain ⟨E, _, g, rfl, hl⟩ := half_integral_graph hx hh
  obtain ⟨o, ho⟩ := exists_root_price g c hl hsym
  obtain ⟨l, htour, hm⟩ :=
    terminal_rooted_four_thirds g hl o ((hall o).terminal hl hx) r c hsym hz ht
  refine ⟨l, htour, hm.trans ?_⟩
  calc
    _ ≤ (4 / 3) * objective c (graphPoint 4 g) -
        (1 / 6) * (4 * objective c (graphPoint 4 g) / Fintype.card V) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left ho (by norm_num)) _
    _ = _ := by ring

/-- One root with a `CubicQuotient` partition into `Chosen` children gives the metric bound of `4 / 3`. -/
theorem cubic_terminal_root_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (o : V) (P : Finpartition (univ.erase o))
    (hchild : ∀ A ∈ P.parts, Chosen x A)
    {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {rG : ↥G.edgeSet}
    (hq : CubicQuotient x P G rG)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3) * objective c x :=
  terminal_root_ratio hx hh o (Or.inr ⟨P, hchild, hq.terminalCutRule⟩) r c hsym hz ht

/-- A `Chosen` complement or a cubic quotient partition into `Chosen` children at each root gives the metric bound for each finite order. -/
theorem cubic_terminal_all_roots_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hall : ∀ o : V, Chosen x (univ.erase o) ∨
      ∃ P : Finpartition (univ.erase o),
        (∀ A ∈ P.parts, Chosen x A) ∧ HasCubicQuotient x P)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x :=
  terminal_all_roots_ratio hx hh
    (fun o => (hall o).imp_right fun ⟨P, hchild, hq⟩ => ⟨P, hchild, hq.terminalCutRule⟩)
    r c hsym hz ht

#print axioms CubicQuotient.terminalCutRule
#print axioms HasCubicQuotient.terminalCutRule
#print axioms terminal_of_cut_rule
#print axioms TerminalRoot.terminal
#print axioms terminal_root_ratio
#print axioms terminal_all_roots_ratio
#print axioms cubic_terminal_root_ratio
#print axioms cubic_terminal_all_roots_ratio

end
end CutParityLaw
