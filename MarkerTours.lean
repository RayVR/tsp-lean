import ShrinkTriples
import TripleFactors
import TriangleMeasure
import TripleCounts
import TourCertificate
import Mathlib.Data.Finset.Card

/-!
# Marker edges in packed tours

Two contracted markers are consecutive in at most two thirds of a tour packing.
If each shore is tight, the fraction equals two thirds.
-/

namespace FractionalCuts
open Finset TourCertificate TSPRealTours
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def markerTours {n : ℕ} (r a b : V) (t : Fin n → List V) : Finset (Fin n) :=
  univ.filter fun s => pathEdgeCount a b r (t s) r = 1

def markerWeight {I : Type} [Fintype I] (w : I → ℝ) (r a b : V)
    (t : I → List V) : ℝ :=
  ∑ i, if pathEdgeCount a b r (t i) r = 1 then w i else 0

private theorem pathEdgeCount_zero_or_one {r a b : V} {l : List V}
    (hn : 3 ≤ Fintype.card V) (ht : IsTour r l) :
    pathEdgeCount a b r l r = 0 ∨ pathEdgeCount a b r l r = 1 := by
  have h := (tourEdge_mem_points hn ht).2.1 a b
  rw [tourEdge_eq_count] at h
  exact h.imp Nat.cast_eq_zero.mp Nat.cast_eq_one.mp

theorem markerTours_card {n : ℕ} {r a b : V} {t : Fin n → List V}
    (hn : 3 ≤ Fintype.card V) (ht : ∀ s, IsTour r (t s)) :
    (markerTours r a b t).card = ∑ s, pathEdgeCount a b r (t s) r := by
  classical
  simp only [markerTours, card_eq_sum_ones, sum_filter, mem_univ, true_and]
  apply sum_congr rfl
  intro s hs
  rcases pathEdgeCount_zero_or_one hn (ht s) with h | h
  · rw [h]
    simp
  · rw [h]
    simp

theorem markerWeight_eq_edge {I : Type} [Fintype I] (w : I → ℝ)
    {r a b : V} {t : I → List V} (hn : 3 ≤ Fintype.card V)
    (ht : ∀ i, IsTour r (t i)) :
    markerWeight w r a b t = ∑ i, w i * tourEdge r (t i) a b := by
  unfold markerWeight
  apply sum_congr rfl
  intro i hi
  rcases pathEdgeCount_zero_or_one hn (ht i) with h | h
  · rw [tourEdge_eq_count, h]
    simp
  · rw [tourEdge_eq_count, h]
    simp

theorem markerWeight_bound {I : Type} [Fintype I]
    {T : V → V → V → ℝ} (hT : TripleWeights T)
    (hn : 4 ≤ Fintype.card V) (w : I → ℝ) {r a b : V}
    {t : I → List V} (ht : ∀ i, IsTour r (t i))
    (hmargin : used T a b = ∑ i, w i * tourEdge r (t i) a b) :
    markerWeight w r a b t ≤ 2 / 3 := by
  rw [markerWeight_eq_edge w (by omega) ht, ← hmargin]
  exact hT.edge_bound hn a b

theorem markerWeight_exact {I : Type} [Fintype I]
    {T : V → V → V → ℝ} (w : I → ℝ) (hsum : ∑ i, w i = 1)
    {r a b : V} {t : I → List V} (ht : ∀ i, IsTour r (t i))
    (hn : 3 ≤ Fintype.card V) (hmarker : used T a b = 2 / 3)
    (hmargin : used T a b = ∑ i, w i * tourEdge r (t i) a b) :
    markerWeight w r a b t = 2 / 3 ∧
      (∑ i, w i) - markerWeight w r a b t = 1 / 3 := by
  have he : markerWeight w r a b t = 2 / 3 := by
    rw [markerWeight_eq_edge w hn ht, ← hmargin, hmarker]
  exact ⟨he, by rw [hsum, he]; norm_num⟩

omit [DecidableEq V] in
private theorem scaled_edge_count {T : V → V → V → ℝ} {q : ℕ}
    {m : V → V → V → ℕ}
    (hscale : ∀ a b c, 3 * (q : ℝ) * T a b c = m a b c) (a b : V) :
    ((∑ c, m a b c : ℕ) : ℝ) = 3 * q * used T a b := by
  simp only [Nat.cast_sum, ← hscale, used, Finset.mul_sum]

theorem packed_marker_tours {T : V → V → V → ℝ} (hT : TripleWeights T)
    (hn : 4 ≤ Fintype.card V) {q : ℕ} (hq : 0 < q)
    {m : V → V → V → ℕ}
    (hscale : ∀ a b c, 3 * (q : ℝ) * T a b c = m a b c)
    {r a b : V} (hp : Packed r q m) :
    ∃ t : Fin (3 * q) → List V,
      (∀ s, IsTour r (t s)) ∧
      (markerTours r a b t).card = ∑ c, m a b c ∧
      (markerTours r a b t).card ≤ 2 * q := by
  obtain ⟨t, ht, hedge⟩ := hp
  refine ⟨t, ht, ?_, ?_⟩
  · rw [markerTours_card (by omega) ht, hedge]
  have hb := hT.edge_bound hn a b
  have hs := scaled_edge_count hscale a b
  rw [markerTours_card (by omega) ht, hedge]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [hs]
  calc
    3 * (q : ℝ) * used T a b ≤ 3 * q * (2 / 3) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((2 * q : ℕ) : ℝ) := by push_cast; ring

theorem packed_marker_crossings {T : V → V → V → ℝ} (hT : TripleWeights T)
    (hn : 4 ≤ Fintype.card V) {q : ℕ} (hq : 0 < q)
    {m : V → V → V → ℕ}
    (hscale : ∀ a b c, 3 * (q : ℝ) * T a b c = m a b c)
    {r a b : V} (hab : a ≠ b) (hp : Packed r q m) :
    ∃ t : Fin (3 * q) → List V,
      (∀ s, IsTour r (t s)) ∧
      (markerTours r a b t).card = ∑ c, m a b c ∧
      (markerTours r a b t).card ≤ 2 * q ∧
      q ≤ (univ \ markerTours r a b t).card ∧
      (∀ s ∈ markerTours r a b t,
        cutWeight (tourEdge r (t s)) {a, b} = 2) ∧
      ∀ s ∈ univ \ markerTours r a b t,
        cutWeight (tourEdge r (t s)) {a, b} = 4 := by
  obtain ⟨t, ht, hcount, hbound⟩ := packed_marker_tours hT hn hq hscale hp
  refine ⟨t, ht, hcount, hbound, ?_, ?_, ?_⟩
  · rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin]
    omega
  · intro s hs
    have hedge := (mem_filter.mp hs).2
    rw [TourMoments.cut_pair (tourEdge_mem_points (by omega) (ht s)).1 hab,
      tourEdge_eq_count, hedge]
    norm_num
  · intro s hs
    have hs' := (mem_sdiff.mp hs).2
    have hne : pathEdgeCount a b r (t s) r ≠ 1 := by
      simpa [markerTours] using hs'
    have hzero : pathEdgeCount a b r (t s) r = 0 :=
      (pathEdgeCount_zero_or_one (by omega) (ht s)).resolve_right hne
    rw [TourMoments.cut_pair (tourEdge_mem_points (by omega) (ht s)).1 hab,
      tourEdge_eq_count, hzero]
    norm_num

theorem packed_marker_tours_exact {T : V → V → V → ℝ}
    (hn : 4 ≤ Fintype.card V) {q : ℕ} (hq : 0 < q)
    {m : V → V → V → ℕ}
    (hscale : ∀ a b c, 3 * (q : ℝ) * T a b c = m a b c)
    {r a b : V} (hab : a ≠ b) (hmarker : used T a b = 2 / 3)
    (hp : Packed r q m) :
    ∃ t : Fin (3 * q) → List V,
      (∀ s, IsTour r (t s)) ∧
      (markerTours r a b t).card = 2 * q ∧
      (univ \ markerTours r a b t).card = q ∧
      (∀ s ∈ markerTours r a b t,
        cutWeight (tourEdge r (t s)) {a, b} = 2) ∧
      ∀ s ∈ univ \ markerTours r a b t,
        cutWeight (tourEdge r (t s)) {a, b} = 4 := by
  obtain ⟨t, ht, hedge⟩ := hp
  have hcard : (markerTours r a b t).card = 2 * q := by
    rw [markerTours_card (by omega) ht, hedge]
    apply Nat.cast_injective (R := ℝ)
    rw [scaled_edge_count hscale, hmarker]
    push_cast
    ring
  refine ⟨t, ht, hcard, ?_, ?_, ?_⟩
  · rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin, hcard]
    omega
  · intro s hs
    have hedge := (mem_filter.mp hs).2
    rw [TourMoments.cut_pair (tourEdge_mem_points (by omega) (ht s)).1 hab,
      tourEdge_eq_count, hedge]
    norm_num
  · intro s hs
    have hs' := (mem_sdiff.mp hs).2
    have hne : pathEdgeCount a b r (t s) r ≠ 1 := by
      simpa [markerTours] using hs'
    have hzero : pathEdgeCount a b r (t s) r = 0 :=
      (pathEdgeCount_zero_or_one (by omega) (ht s)).resolve_right hne
    rw [TourMoments.cut_pair (tourEdge_mem_points (by omega) (ht s)).1 hab,
      tourEdge_eq_count, hzero]
    norm_num

theorem tight_shores_cut {U : V → V → V → ℝ} (hU : TripleWeights U)
    (S : Finset V)
    (hS : tripleMass U S = 2 * ((S.card : ℝ) - 2))
    (hC : tripleMass U Sᶜ = 2 * ((Sᶜ.card : ℝ) - 2)) :
    cutWeight (used U) S = 8 / 3 := by
  have hiS : HalfCuts.weigh U (HalfCuts.contained S) = (S.card : ℝ) - 2 := by
    rw [HalfCuts.weigh_contained_eq, hS]
    ring
  have hiC : HalfCuts.weigh U (HalfCuts.contained Sᶜ) = (Sᶜ.card : ℝ) - 2 := by
    rw [HalfCuts.weigh_contained_eq, hC]
    ring
  have hmS := HalfCuts.hits_mass hU S
  have hmC := HalfCuts.hits_mass hU Sᶜ
  rw [compl_compl] at hmC
  have hsendsS : HalfCuts.weigh U (HalfCuts.sends S) = 2 := by
    rw [hiS] at hmS
    rw [hiC] at hmC
    linarith
  have hsendsC : HalfCuts.weigh U (HalfCuts.sends Sᶜ) = 2 := by
    rw [hiS] at hmS
    rw [hiC] at hmC
    linarith
  have hcut := HalfCuts.spare_cut hU S
  unfold HalfCuts.spare at hcut
  rw [hsendsS, hsendsC] at hcut
  linarith

theorem tight_contraction_marker_edge {U : V → V → V → ℝ}
    (hU : TripleWeights U) (S : Finset V) (hS : 3 ≤ S.card)
    (hcomp : 2 ≤ Sᶜ.card)
    (hmS : tripleMass U S = 2 * ((S.card : ℝ) - 2))
    (hmC : tripleMass U Sᶜ = 2 * ((Sᶜ.card : ℝ) - 2)) :
    ∃ T : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) →
        (Fin 2 ⊕ {v // v ∉ S}) → ℝ,
      TripleWeights T ∧
      4 ≤ Fintype.card (Fin 2 ⊕ {v // v ∉ S}) ∧
      used T (.inl 0) (.inl 1) = 2 / 3 := by
  obtain ⟨T, hT, hn, _, _, _, hedge⟩ := shrink_tight_triples hU S hS hcomp hmS
  refine ⟨T, hT, hn, ?_⟩
  rw [hedge, tight_shores_cut hU S hmS hmC]
  norm_num

theorem tight_contraction_packed_tours {U : V → V → V → ℝ}
    (hU : TripleWeights U) (S : Finset V) (hS : 3 ≤ S.card)
    (hcomp : 2 ≤ Sᶜ.card)
    (hmS : tripleMass U S = 2 * ((S.card : ℝ) - 2))
    (hmC : tripleMass U Sᶜ = 2 * ((Sᶜ.card : ℝ) - 2)) :
    ∃ T : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) →
        (Fin 2 ⊕ {v // v ∉ S}) → ℝ,
      TripleWeights T ∧
      4 ≤ Fintype.card (Fin 2 ⊕ {v // v ∉ S}) ∧
      ∀ (q : ℕ), 0 < q →
      ∀ m : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) →
          (Fin 2 ⊕ {v // v ∉ S}) → ℕ,
        (∀ a b c, 3 * (q : ℝ) * T a b c = m a b c) →
        ∀ r, Packed r q m →
          ∃ t : Fin (3 * q) → List (Fin 2 ⊕ {v // v ∉ S}),
            (∀ s, IsTour r (t s)) ∧
            (markerTours r (.inl 0) (.inl 1) t).card = 2 * q ∧
            (univ \ markerTours r (.inl 0) (.inl 1) t).card = q ∧
            (∀ s ∈ markerTours r (.inl 0) (.inl 1) t,
              cutWeight (tourEdge r (t s)) {(.inl 0), (.inl 1)} = 2) ∧
            ∀ s ∈ univ \ markerTours r (.inl 0) (.inl 1) t,
              cutWeight (tourEdge r (t s)) {(.inl 0), (.inl 1)} = 4 := by
  obtain ⟨T, hT, hn, hedge⟩ :=
    tight_contraction_marker_edge hU S hS hcomp hmS hmC
  refine ⟨T, hT, hn, ?_⟩
  intro q hq m hscale r hp
  exact packed_marker_tours_exact hn hq hscale (by simp) hedge hp

#print axioms markerTours_card
#print axioms markerWeight_bound
#print axioms markerWeight_exact
#print axioms packed_marker_tours
#print axioms packed_marker_crossings
#print axioms packed_marker_tours_exact
#print axioms tight_shores_cut
#print axioms tight_contraction_marker_edge
#print axioms tight_contraction_packed_tours

end
end FractionalCuts
