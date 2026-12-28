import ColoredExpansion
import ExpansionSimple
import GraphRepresentation
import RegularTwins

/-!
# A uniform bipartite subtour point above a rational point

Each base city gives two vertices. A complete bipartite region replaces
each of these vertices. The projection preserves the objective for all
symmetric costs with zero diagonal.
-/

namespace RailBridge.Join

open Finset FractionalCuts

noncomputable section

/-- Use two vertices for each city before replacement by bipartite regions. -/
theorem twin_graph {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (h : ℕ) (hh : 0 < h) (hs : ∀ i j, ∃ a : ℕ, (h : ℝ) * x i j = (a : ℝ)) :
    ∃ (E : Type) (_ : Fintype E) (G : E → (V × Bool) × (V × Bool)),
      (∀ e, (G e).1.2 ≠ (G e).2.2) ∧
      (∀ q : V × Bool → ℕ, (∑ e, (q (G e).1 + q (G e).2)) = (h+h) * ∑ v, q v) ∧
      (∀ f, PathSubtour.Nonconstant f → h+h ≤ boundary G f) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        2 / ((h+h : ℕ) : ℝ) * (∑ e, c (G e).1.1 (G e).2.1) = objective c x := by
  let k := h + h
  have hk : 2 ≤ k := by unfold k; omega
  have hscale (i j : V) : ∃ a : ℕ, (k : ℝ) * x i j = 2 * (a : ℝ) := by
    obtain ⟨a,ha⟩ := hs i j
    refine ⟨a, ?_⟩
    rw [← ha, show k = h + h from rfl, Nat.cast_add]
    ring
  obtain ⟨E,hE,g,hg,hdeg,hcut,hpoint⟩ := graph_representation hx k (by omega) hscale
  classical
  obtain ⟨d, hd, hdg⟩ := regular_orientation hh hg hdeg hcut
  let G := twinEdges d h
  have hcol : ∀ e, (G e).1.2 ≠ (G e).2.2 := by
    rintro (e|⟨v,i⟩) <;> exact Bool.false_ne_true
  have hc : ∀ f, PathSubtour.Nonconstant f → k ≤ boundary G f :=
    twins_cut hd (fun q => (hdg q).2) hcut
  refine ⟨_,inferInstance,G,hcol,twins_degree hdg,hc,?_⟩
  intro c hsym hdiag
  rw [twins_cost h hd c hsym hdiag,hpoint,graphPoint_cost k g c hsym]

#print axioms twin_graph

/-- At scale h, the new point has only the positive weight 1/h. -/
theorem uniform_lift {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (h : ℕ) (hh : 0 < h) (hs : ∀ i j, ∃ a : ℕ, (h : ℝ) * x i j = (a : ℝ)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (p : W → V)
      (y : W → W → ℝ) (z : W → Bool),
      Fintype.card W = Fintype.card V * 2 * (4 * h - 1) ∧
      Function.Surjective p ∧ SubtourFeasible y ∧
      (∀ i j, y i j = 0 ∨ y i j = 1 / (h : ℝ)) ∧
      (∀ i j, z i = z j → y i j = 0) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        objective (fun i j => c (p i) (p j)) y = objective c x := by
  let k := h + h
  have hk : 2 ≤ k := by unfold k; omega
  obtain ⟨E,hE,G,hcol,hdeg,hc,hcost⟩ := twin_graph hx h hh hs
  classical
  have hG : ∀ e, (G e).1 ≠ (G e).2 := fun e he => hcol e (congrArg Prod.snd he)
  obtain ⟨t, ht⟩ := ports_exist G hG hdeg
  let W := Σ _ : V × Bool, Fin (k - 1) ⊕ Fin k
  let p := fun w : W => w.1.1
  let y := graphPoint k (bipartiteExpansion G t (k - 1))
  obtain ⟨z, hz⟩ := expansion_colors t Prod.snd hcol
  refine ⟨W, inferInstance, inferInstance, p, y, z, ?_, ?_, expansion_feasible hk hG hc t ht,
    ?_, hz, ?_⟩
  · simp only [W, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin,
      sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul]
    congr 1
    unfold k
    omega
  · exact fun v => ⟨⟨(v, false), .inr ⟨0, by omega⟩⟩, rfl⟩
  · have hr : (2 : ℝ) / k = 1 / (h : ℝ) := by
      unfold k
      rw [Nat.cast_add]
      have hr : 0 < (h : ℝ) := by exact_mod_cast hh
      field_simp
      ring
    exact fun i j => (regular_bipartite_expansion_simple G hG t ht i j).imp_right
      fun ha => ha.trans hr
  · intro c hsym hdiag
    have he := expansion_cost (g := G) t (fun i j => c i.1 j.1)
      (fun _ _ => hsym _ _) (fun _ => hdiag _)
    exact he.trans (hcost c hsym hdiag)

#print axioms uniform_lift

end
end RailBridge.Join
