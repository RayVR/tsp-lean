import EvenLoads

/-!
# Walk budgets from a core multigraph

An even connected cap multigraph gives one connected even walk table.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

noncomputable section

/-- Feasible upper bounds on the total load of each edge for a list of n walks. -/
def edgeLoads {I : Type} [Fintype I] [DecidableEq I] (R : Equiv.Perm (I × Bool))
    (n : ℕ) : Set ℕ :=
  {c | ∃ f : Fin n → I × Bool → ℕ,
    (∀ j i, Even (∑ p ∈ LineCore.incident R i, f j p)) ∧
    (∀ j, Connected (fun p : I × Bool ↦ (p.1,(R p).1))
      (univ.filter fun p ↦ 0 < f j p)) ∧
    ∀ p, (∑ j, f j p) ≤ c}

/-- These walks have an edge budget, with no split condition at a vertex. -/
def CoreCover {V : Type} [Fintype V] [DecidableEq V]
    (R : Equiv.Perm (V × Bool)) (k : ℕ) : Prop :=
  2 * k ∈ edgeLoads R (3 * k)

theorem LineCore.SplitCover.core {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} {k : ℕ} (h : LineCore.SplitCover R k) :
    CoreCover R k := by
  obtain ⟨f,he,_,hc,_,hb⟩ := h
  exact ⟨f,he,hc,hb⟩

/-- The incident set counts each edge copy of a loopless rotation once. -/
theorem rotation_degree {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)} (hR : ∀ p, p.1 ≠ (R p).1)
    (f : V × Bool → ℕ) (v : V) :
    loadDegree (fun p => (p.1,(R p).1)) f v = ∑ p ∈ LineCore.incident R v, f p := by
  rw [LineCore.incident,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p.1 = v
  · have hn : (R p).1 ≠ v := fun he => hR p (h.trans he.symm)
    simp [h,hn]
  simp [h]

/-- The edge-copy test is exact for the specified rotation. -/
theorem walk_budget_iff_core {V : Type} [Fintype V] [DecidableEq V]
    {R : Equiv.Perm (V × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hvalue : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, c p.1 (R p).1) / 2)
    {m B : ℕ} : WalkPacking x m (2 * B) ↔ B ∈ edgeLoads R m := by
  let g := fun p : V × Bool => (p.1,(R p).1)
  have hd (f : V × Bool → ℕ) (v : V) :
      loadDegree g f v = ∑ p ∈ LineCore.incident R v, f p := rotation_degree hR f v
  rw [half_edge_loads hx g hR hvalue]
  constructor
  · rintro ⟨a,hb,ha⟩
    exact ⟨a,fun j v => hd (a j) v ▸ (ha j).1 v,fun j => (ha j).2,hb⟩
  rintro ⟨a,he,hc,hb⟩
  exact ⟨a,hb,fun j => ⟨fun v => by rw [hd]; exact he j v,hc j⟩⟩

#print axioms walk_budget_iff_core

end

end RailBridge.Subdivision
