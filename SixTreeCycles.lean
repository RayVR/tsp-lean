import SixTreeQuotient

/-!
# Three tours for a cycle-cut point

Choose a positive edge before the metric. The same three tours work
for every symmetric metric. Their total cost saves twice the price
of one copy of the chosen edge.
-/

namespace CutParityLaw.Six

open Finset RailBridge FractionalCuts TSPRealTours
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {g : E → V × V}

/-- Each tight set in a cycle-cut point admits the recursive six rows. -/
theorem cycle_ordered (hl : ∀ e, (g e).1 ≠ (g e).2) (hx : SubtourFeasible (graphPoint 4 g))
    (h : HasStrictCycleCuts (graphPoint 4 g)) {S : Finset V} (hS : IsTightCut (graphPoint 4 g) S) :
    Ordered g S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hs : S.card ≤ 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp (hs.antisymm (card_pos.mpr hS.1))
      exact Ordered.one hl v ((graph_tight g _).mp hS.2.2)
    obtain ⟨A,B,ha,hb,has,hbs,he⟩ := h S hS (by omega)
    obtain ⟨C,D,hc,hd,hdis,hcd⟩ := exists_disjoint_tight_split hx ha hb has hbs he
    let P : Finpartition S := (Finpartition.indiscrete hc.1.ne_empty).extend hd.1.ne_empty hdis hcd
    have hp : P.parts.card = 2 := by
      unfold P
      rw [Finpartition.card_extend]
      simp [Finpartition.indiscrete]
    refine Ordered.split P hx hS hp.ge (.inl hp) ?_
    intro i
    have hsum := card_union_of_disjoint hdis
    rw [hcd] at hsum
    have hi : i.val ∈ insert D ({C} : Finset (Finset V)) := i.property
    rcases mem_insert.mp hi with h|h
    · rw [h]
      exact ih D.card (by have := card_pos.mpr hc.1; omega) hd rfl
    · rw [mem_singleton] at h
      rw [h]
      exact ih C.card (by have := card_pos.mpr hd.1; omega) hc rfl

/-- All triples of pairs on three distinct pins are possible. -/
def TrianglesAt (g : E → V × V) (S : Finset V) : Prop :=
  ∃ p : Fin 4 ≃ ↥(rim g S), TripleRows (core g S) (near g S ∘ p) 1 0

/-- One root with the triangle property suffices for a prescribed incident edge. -/
theorem rooted_three_tours [Nontrivial V] (hl : ∀ e, (g e).1 ≠ (g e).2) (o : V)
    (h : TrianglesAt g (univ.erase o))
    (d : E) (hd : (g d).1 = o ∨ (g d).2 = o) (r : V) :
    ∃ l : Fin 3 → List V, (∀ i, IsTour r (l i)) ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) + 2 * c (g d).1 (g d).2 ≤ 4 * objective c (graphPoint 4 g) := by
  obtain ⟨p,hp⟩ := h
  have hm : d ∈ rim g (univ.erase o) := by
    rcases hd with h|h
    · simp [← h,hl d,(hl d).symm]
    · simp [← h,hl d,(hl d).symm]
  obtain ⟨j,hj⟩ := p.surjective ⟨d,hm⟩
  obtain ⟨b,hb,he⟩ := root_prices g hl o p
  obtain ⟨l,hL,hh⟩ := (hp.omit_edge j).three_tours b hb r
  refine ⟨l,hL,?_⟩
  intro c hs hz ht
  have hc := hh c hs hz ht
  rw [(he c hs).1,(he c hs).2.1 j,hj] at hc
  exact hc

/-- Any positive edge of a half-integral cycle-cut point gives three fixed tours.
The saving is twice its metric cost, also when its value in the point is one half. -/
theorem cycle_three_tours {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (h : HasStrictCycleCuts x)
    {u v : V} (huv : 0 < x u v) (r : V) :
    ∃ l : Fin 3 → List V, (∀ i, IsTour r (l i)) ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (l i) r) + 2 * c u v ≤ 4 * objective c x := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx r
  obtain ⟨D,_,g,rfl,hl⟩ := half_integral_graph hx hh
  have hed : ∃ d, (u = (g d).1 ∧ v = (g d).2) ∨ (u = (g d).2 ∧ v = (g d).1) := by
    by_contra hn
    have h0 (d : D) : edgeInd (g d).1 (g d).2 u v = 0 := by
      obtain ⟨h₁,h₂⟩ := not_or.mp (not_exists.mp hn d)
      simp [edgeInd,h₁,h₂]
    simp [graphPoint,h0] at huv
  obtain ⟨d,hd⟩ := hed
  have he : (g d).1 = u ∨ (g d).2 = u := hd.imp (fun hv => hv.1.symm) (fun hv => hv.1.symm)
  obtain ⟨w,hw⟩ := exists_ne u
  have hS : IsTightCut (graphPoint 4 g) (univ.erase u) := by
    rw [← compl_singleton]
    exact isTightCut_compl hx.symm (isTightCut_singleton hx hw.symm)
  obtain ⟨p,hp⟩ := cycle_ordered hl hx h hS
  obtain ⟨l,hL,hc⟩ := rooted_three_tours hl u ⟨p,hp.top.three⟩ d he r
  refine ⟨l,hL,?_⟩
  intro c hs hz ht
  have hd' : c u v = c (g d).1 (g d).2 := by
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact hs _ _
  rw [hd']
  exact hc c hs hz ht

#print axioms cycle_ordered
#print axioms rooted_three_tours
#print axioms cycle_three_tours

end
end CutParityLaw.Six
