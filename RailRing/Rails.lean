import RailRing.Formula
import CycleTours
import RailCopies
import RailLower
import RailPoint

/-!
# A tour for each single lap

One arc in each slot joins the specified ends of the paths.
The resulting even graph has the same number of edges and vertices.
The tour preserves all signed symmetric costs.
-/

namespace RailRing
open Finset RailBridge RailMixture TSPRealTours
noncomputable section

variable {V : Type} {n : ℕ}

/-- Each list gives the cities of a rail in order. -/
structure Rails (L : Fin n → List V) : Prop where
  size : 3 ≤ n
  length : ∀ i, 2 ≤ (L i).length
  simple : ∀ i, (L i).Nodup
  disjoint : ∀ i j, i ≠ j → (L i).Disjoint (L j)
  cover : ∀ v, ∃ i, v ∈ L i

def port (r : V) (L : Fin n → List V) (i : Fin n) (a : Bool) : V :=
  if a then D r L i else H r L i

variable {L : Fin n → List V}

theorem Rails.port_mem (h : Rails L) (r : V) (i : Fin n) (a : Bool) :
    port r L i a ∈ L i := by
  cases a
  · exact H_mem r L h.length i
  · exact D_mem r L h.length i

theorem Rails.size_le [Fintype V] (h : Rails L) : 3 ≤ Fintype.card V := by
  have ht := card_ge_rails L h.simple h.disjoint h.cover h.length
  rw [Fintype.card_fin] at ht
  exact h.size.trans (by omega)

private theorem edge_count [Fintype V] (h : Rails L) :
    Fintype.card (RailEdge L ⊕ Fin n) = Fintype.card V := by
  rw [Fintype.card_sum, card_eq_rail_lengths L h.simple h.disjoint h.cover,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  conv_lhs => rhs; rw [show n = ∑ _i : Fin n, 1 from by simp]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.sub_add_cancel (le_trans (by decide) (h.length i))

variable [NeZero n]

def arcCost (r : V) (L : Fin n → List V) (c : V → V → ℝ) : Flow n :=
  fun i a b => c (port r L i a) (port r L (i+1) (!b))

def value (r : V) (L : Fin n → List V) (w : Flow n) (c : V → V → ℝ) : ℝ :=
  (∑ i, line c (L i)) + ∑ i, ∑ a, ∑ b, w i a b * arcCost r L c i a b

theorem value_lap (r : V) (L : Fin n → List V) (u : Word n) (c : V → V → ℝ) :
    value r L (lap u) c =
    (∑ i, line c (L i)) + ∑ i, arcCost r L c i (u i) (u (i+1)) := by
  simp [value, lap, ite_and, ite_mul, ← ite_sum_zero]

private def ends (r : V) (L : Fin n → List V) (u : Word n) :
    (RailEdge L ⊕ Fin n) → V × V :=
  Sum.elim (railEnds L) fun i => (port r L i (u i), port r L (i+1) (!(u (i+1))))

private theorem no_loops (h : Rails L) (r : V) (u : Word n) (e : RailEdge L ⊕ Fin n) :
    (ends r L u e).1 ≠ (ends r L u e).2 := by
  cases e with
  | inl e =>
    intro he
    have heq := (h.simple e.1).get_inj_iff.mp
      (show (L e.1).get ⟨e.2, by omega⟩ = (L e.1).get ⟨e.2+1, by omega⟩ from he)
    have := congrArg Fin.val heq
    simp at this
  | inr i =>
    intro he
    change port r L i (u i) = port r L (i+1) (!(u (i+1))) at he
    exact h.disjoint i (i+1) (PrismBarrier.add_one_ne_self h.size i).symm
      (h.port_mem r i (u i)) (he.symm ▸ h.port_mem r (i+1) (!(u (i+1))))

private theorem even_ends (h : Rails L) (r : V) (u : Word n) (g : V → ZMod 2) :
    (∑ e, (g (ends r L u e).1 + g (ends r L u e).2)) = 0 := by
  have hrail := sum_railEdges_parity L g (fun i => Nat.le_of_succ_le (h.length i)) r univ
  simp only [mem_univ, if_true] at hrail
  rw [Fintype.sum_sum_type]
  simp only [ends, Sum.elim_inl, Sum.elim_inr, hrail]
  have shift : (∑ i, g (port r L (i+1) (!(u (i+1))))) =
      ∑ i, g (port r L i (!(u i))) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => g (port r L i (!(u i))))
  rw [sum_add_distrib (s := univ) (f := fun i => g (port r L i (u i))),
    shift,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  change (g (H r L i) + g (D r L i)) + _ = _
  cases hbit : u i
  · exact htwo _
  · simp only [port, Bool.not_true, Bool.false_eq_true, if_true, if_false]
    rw [add_comm (g (D r L i)) (g (H r L i))]
    exact htwo _

private theorem connected (h : Rails L) (r : V) (u : Word n)
    (g : V → Bool) (hg : ∀ e, g (ends r L u e).1 = g (ends r L u e).2) :
    ∀ x y, g x = g y := by
  have hr := eq_head_of_eq_railEnds L g r (fun e => hg (.inl e))
  have hs (i : Fin n) : g ((L i).headD r) = g ((L (i+1)).headD r) :=
    (hr _ _ (h.port_mem r _ (u i))).symm.trans <| (hg (.inr i)).trans <|
      hr _ _ (h.port_mem r _ _)
  have ha (k : ℕ) : g ((L k).headD r) = g ((L 0).headD r) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      push_cast
      exact (hs k).symm.trans ih
  have hv (x : V) : g x = g ((L 0).headD r) := by
    obtain ⟨i,hi⟩ := h.cover x
    exact (hr _ _ hi).trans (by simpa using ha i.val)
  exact fun x y => (hv x).trans (hv y).symm

theorem Rails.tour [Fintype V] [DecidableEq V] (h : Rails L) (r : V) (u : Word n) :
    ∃ l, IsTour r l ∧ ∀ c : V → V → ℝ, (∀ x y, c x y = c y x) →
      pathCost c r l r = value r L (lap u) c := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.size_le; omega)
  obtain ⟨l,hl,he⟩ := Paired.tour_of_edge_count (no_loops h r u)
    (edge_count h) r (even_ends h r u) (connected h r u)
  refine ⟨l, hl,fun c hc => ?_⟩
  have he' := sum_railEdges L c univ
  simp only [mem_univ, if_true] at he'
  rw [he c hc, value_lap, Fintype.sum_sum_type]
  simp only [ends, Sum.elim_inl, Sum.elim_inr, he', arcCost]

#print axioms Rails.tour

end
end RailRing
