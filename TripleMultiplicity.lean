import RailTripleCover
import PetersenWalks
import CubicTours

/-!
# Multipliers for exact packings of integral triples

A single tensor excludes all odd multipliers below a prescribed threshold.
A universal even multiplier would also give a perfect matching cover
of every connected bridgeless cubic graph.
-/

namespace FractionalCuts

open Finset RailBridge.Subdivision

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem double_entries {x : V → V → ℝ}
    (h : ∀ a b, x a b = 0 ∨ x a b = 1/2 ∨ x a b = 1) (a b : V) :
    ∃ m : ℕ, 2 * x a b = m := by
  rcases h a b with h | h | h
  · exact ⟨0,by simp [h]⟩
  · exact ⟨1,by norm_num [h]⟩
  · exact ⟨2,by norm_num [h]⟩

/-- One integral system rules out every odd multiplier below `d`, at every root.
Its projection still belongs to the first closure. -/
theorem odd_packing_obstruction (d : ℕ) (hd : 1 ≤ d) (hn : 15 * (d+1) ≤ Fintype.card V) :
    ∃ (U : V → V → V → ℝ) (m : V → V → V → ℕ), TripleWeights U ∧ TripleCounts 1 m ∧
      (∀ i j l, 3 * U i j l = m i j l) ∧ HalfCuts.FirstClosure (used U) ∧
      ∀ (r : V) (k : ℕ), Odd k → k < d → ¬ Packed r k (fun i j l => k * m i j l) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨x,hx,hh,_,_,_,hw,_⟩ := Petersen.walk_threshold r d hd hn
  obtain ⟨U,m,hu,hm,hi,hc,hp,_⟩ :=
    half_integral_projection hx.1 (double_entries hh) (by omega)
  refine ⟨U,m,hu,hm,hi,hc,fun a k hk hl he => ?_⟩
  exact (Nat.not_even_iff_odd.mpr hk) (((hw k).mp (hp a k he)).resolve_right (not_le.mpr hl))

/-- Exact decomposition at the input denominator fails even for integral triples. -/
theorem not_triple_packing (r : V) (hn : 45 ≤ Fintype.card V) : ¬ TriplePacking r := by
  obtain ⟨_,m,_,hm,_,_,h⟩ := odd_packing_obstruction (V := V) 2 (by decide) hn
  exact fun hp => h r 1 (by decide) (by decide) (by simpa using hp 1 m hm)

/-- The same integral system admits all even multipliers and excludes each
odd multiplier below the path length. The projection belongs to the tour hull. -/
theorem petersen_triple_packing (n : ℕ) :
    ∃ (U : City Petersen.Edge (n+2) → City Petersen.Edge (n+2) → City Petersen.Edge (n+2) → ℝ)
      (m : City Petersen.Edge (n+2) → City Petersen.Edge (n+2) → City Petersen.Edge (n+2) → ℕ),
      TripleWeights U ∧ TripleCounts 1 m ∧ (∀ i j l, 3 * U i j l = m i j l) ∧
      ∀ r, used U ∈ convexHull ℝ (TourHull.points r) ∧
        (∀ k, Even k → Packed r k (fun i j l => k * m i j l)) ∧
        ∀ k, k < n+2 → (Packed r k (fun i j l => k * m i j l) ↔ Even k) := by
  obtain ⟨U,m,hu,hm,hi,_,h⟩ :=
    triangle_rail_packing n Petersen.rotor_ne Petersen.rotor_four Petersen.rotor_three
  refine ⟨U,m,hu,hm,hi,fun r => ?_⟩
  obtain ⟨ht,hp,he⟩ := h r
  exact ⟨ht,fun k hk => hp k ((Petersen.cover_iff_even k).mpr hk),
    fun k hk => (he k hk).trans (Petersen.cover_iff_even k)⟩

/-- A single point of the tour hull records the perfect matching covers of a
connected bridgeless cubic graph up to any prescribed finite multiplier. -/
theorem cubic_triple_packing {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3) (hc : G.Connected) (hb : ∀ e, ¬ G.IsBridge e) (n : ℕ) :
    ∃ (U : City ↥G.edgeSet (n+2) → City ↥G.edgeSet (n+2) → City ↥G.edgeSet (n+2) → ℝ)
      (m : City ↥G.edgeSet (n+2) → City ↥G.edgeSet (n+2) → City ↥G.edgeSet (n+2) → ℕ),
      TripleWeights U ∧ TripleCounts 1 m ∧ (∀ i j l, 3 * U i j l = m i j l) ∧
      ∀ r, used U ∈ convexHull ℝ (TourHull.points r) ∧
        (∀ k, PerfectCover G k → Packed r k (fun i j l => k * m i j l)) ∧
        ∀ k, k < n+2 → (Packed r k (fun i j l => k * m i j l) ↔ PerfectCover G k) := by
  obtain ⟨d,R,he,ht,hR,htri,hs,h4,_,hex⟩ := cubic_tours hg hc hb
  obtain ⟨a,_⟩ := hex 2 le_rfl
  haveI : Nonempty ↥G.edgeSet := ⟨a.1⟩
  have hm (k : ℕ) : Cover R k ↔ PerfectCover G k :=
    cubic_matching hg d R he ht hR htri hs k
  obtain ⟨U,m,hu,hc,hi,_,h⟩ := triangle_rail_packing n hR h4 htri
  refine ⟨U,m,hu,hc,hi,fun r => ?_⟩
  obtain ⟨ht,hp,he⟩ := h r
  exact ⟨ht,fun k hk => hp k ((hm k).mpr hk),fun k hk => (he k hk).trans (hm k)⟩

/-- Even a multiplier bound restricted to projections already in the tour hull
would give the same multiplier for perfect matching covers of cubic graphs. -/
theorem perfect_cover_of_packing {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3) (hc : G.Connected) (hb : ∀ e, ¬ G.IsBridge e) (k : ℕ)
    (hp : ∀ (W : Type) [Fintype W] [DecidableEq W] (_ : 3 ≤ Fintype.card W)
      (r : W) (U : W → W → W → ℝ) (m : W → W → W → ℕ), TripleWeights U → TripleCounts 1 m →
      (∀ i j l, 3 * U i j l = m i j l) → used U ∈ convexHull ℝ (TourHull.points r) →
      Packed r k (fun i j l => k * m i j l)) : PerfectCover G k := by
  obtain ⟨U,m,hu,hm,hi,h⟩ := cubic_triple_packing hg hc hb k
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨u,huv⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hg v]; decide)
  let r : City ↥G.edgeSet (k+2) := (⟨s(v,u),huv⟩,0)
  obtain ⟨ht,_,he⟩ := h r
  exact (he k (by omega)).mp (hp _ (rail_card r (by omega)) r U m hu hm hi ht)

#print axioms odd_packing_obstruction
#print axioms not_triple_packing
#print axioms petersen_triple_packing
#print axioms cubic_triple_packing
#print axioms perfect_cover_of_packing

end FractionalCuts
