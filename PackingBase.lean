import TripleCounts
import TripleFactors
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact integer decompositions on three or four cities

Each edge weight is equal to its upper bound. The cycles below use all copies.
-/

namespace FractionalCuts
open Finset TourCertificate TSPRealTours
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def fourOrder (k : Fin 3) : List (Fin 4) :=
  if k = 0 then [0, 1, 2, 3]
  else if k = 1 then [0, 1, 3, 2]
  else [0, 2, 1, 3]

private def fourTour (r : Fin 4) (k : Fin 3) : List (Fin 4) :=
  ((fourOrder k).rotate ((fourOrder k).idxOf r)).tail

private theorem fourTour_isTour (r : Fin 4) (k : Fin 3) :
    IsTour r (fourTour r k) := by
  fin_cases r <;> fin_cases k <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    intro v <;> fin_cases v <;> decide

private theorem fourTour_edges (r i j : Fin 4) :
    (∑ k : Fin 3, pathEdgeCount i j r (fourTour r k) r) =
      if i = j then 0 else 2 := by
  fin_cases r <;> fin_cases i <;> fin_cases j <;> decide

private def threeTour (r : Fin 3) : List (Fin 3) :=
  ([0, 1, 2].rotate ([0, 1, 2].idxOf r)).tail

private theorem threeTour_isTour (r : Fin 3) : IsTour r (threeTour r) := by
  fin_cases r <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    intro v <;> fin_cases v <;> decide

private theorem threeTour_edges (r i j : Fin 3) :
    pathEdgeCount i j r (threeTour r) r = if i = j then 0 else 1 := by
  fin_cases r <;> fin_cases i <;> fin_cases j <;> decide

omit [Fintype V] [DecidableEq V] in
private theorem isTour_map_equiv {W : Type}
    (e : V ≃ W) {r : W} {l : List W} (h : IsTour r l) :
    IsTour (e.symm r) (l.map e.symm) := by
  refine ⟨h.1.map e.symm.injective, ?_, ?_⟩
  · intro hr
    obtain ⟨a, ha, har⟩ := List.mem_map.mp hr
    have : a = r := e.symm.injective har
    exact h.2.1 (this ▸ ha)
  · intro v
    rcases h.2.2 (e v) with hv | hv
    · left
      simpa using congrArg e.symm hv
    · right
      exact List.mem_map.mpr ⟨e v, hv, by simp⟩

omit [Fintype V] in
private theorem pathEdgeCount_map_equiv {W : Type} [DecidableEq W]
    (e : V ≃ W) (u v : V) (r z : W) (l : List W) :
    pathEdgeCount u v (e.symm r) (l.map e.symm) (e.symm z) =
      pathEdgeCount (e u) (e v) r l z := by
  induction l generalizing r with
  | nil => simp [pathEdgeCount, edgeUse, e.symm_apply_eq]
  | cons a l ih => simp [pathEdgeCount, edgeUse, ih, e.symm_apply_eq]

private theorem edge_count {q : ℕ} {m : V → V → V → ℕ}
    (hm : TripleCounts q m) (k : ℕ)
    (h : (Fintype.card V = 3 ∧ k = 3 * q) ∨ (Fintype.card V = 4 ∧ k = 2 * q))
    (i j : V) : (∑ l, m i j l) = if i = j then 0 else k := by
  let U := fun a b c => (m a b c : ℝ) / (3 * q)
  have hu : TripleWeights U := hm.weights
  have hq := hm.positive
  have hub (a : V) (_ : a ∈ univ) : (∑ l, m i a l) ≤ if i = a then 0 else k := by
    have he : (∑ l, m i a l : ℕ) = (3 * q : ℝ) * used U i a := by
      simp only [U,used,← sum_div,← Nat.cast_sum]
      field_simp
    apply (Nat.cast_le (α := ℝ)).mp
    rw [he]
    split_ifs with ha
    · simp [← ha,hu.diagonal]
    rcases h with ⟨hn,rfl⟩ | ⟨hn,rfl⟩
    · have hc : ({i,a} : Finset V).card = 2 := by simp [ha]
      have hp : ({i,a} : Finset V) ≠ univ := by
        intro hp
        rw [hp,card_univ,hn] at hc
        contradiction
      have hb := hu.feasible.subtour {i,a} (by simp) hp
      rw [TourMoments.cut_pair hu.feasible ha] at hb
      push_cast
      nlinarith
    have hb := hu.edge_bound hn.ge i a
    push_cast
    nlinarith
  apply (sum_eq_sum_iff_of_le hub).mp _ j (mem_univ _)
  rw [hm.degree,← add_sum_erase _ _ (mem_univ i)]
  have he : (∑ a ∈ univ.erase i, if i = a then 0 else k) =
      ∑ _a ∈ univ.erase i, k := sum_congr rfl fun a ha =>
        if_neg (Ne.symm (mem_erase.mp ha).1)
  rw [he,sum_const,card_erase_of_mem (mem_univ i),card_univ]
  rcases h with ⟨hn,rfl⟩ | ⟨hn,rfl⟩ <;> simp [hn] <;> omega

theorem triplePacking_three (r : V) (hcard : Fintype.card V = 3) :
    TriplePacking r := by
  intro q m hm
  let e : V ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  refine ⟨fun _ => (threeTour (e r)).map e.symm, ?_, ?_⟩
  · intro s
    simpa using isTour_map_equiv e (threeTour_isTour (e r))
  · intro i j
    calc
      (∑ _s : Fin (3 * q),
          pathEdgeCount i j r ((threeTour (e r)).map e.symm) r) =
          (3 * q) * pathEdgeCount i j r ((threeTour (e r)).map e.symm) r := by
            simp
      _ = (3 * q) * pathEdgeCount (e i) (e j) (e r) (threeTour (e r)) (e r) := by
            congr 1
            simpa using pathEdgeCount_map_equiv e i j (e r) (e r) (threeTour (e r))
      _ = (3 * q) * (if e i = e j then 0 else 1) := by rw [threeTour_edges]
      _ = if i = j then 0 else 3 * q := by simp [e.injective.eq_iff]
      _ = ∑ l, m i j l := (edge_count hm (3*q) (.inl ⟨hcard,rfl⟩) i j).symm

theorem triplePacking_four (r : V) (hcard : Fintype.card V = 4) :
    TriplePacking r := by
  intro q m hm
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let E : Fin (3 * q) ≃ Fin q × Fin 3 :=
    (finCongr (Nat.mul_comm 3 q)).trans finProdFinEquiv.symm
  refine ⟨fun s => (fourTour (e r) (E s).2).map e.symm, ?_, ?_⟩
  · intro s
    simpa using isTour_map_equiv e (fourTour_isTour (e r) (E s).2)
  · intro i j
    calc
      (∑ s, pathEdgeCount i j r ((fourTour (e r) (E s).2).map e.symm) r) =
          ∑ z : Fin q × Fin 3,
            pathEdgeCount i j r ((fourTour (e r) z.2).map e.symm) r := by
              rw [← E.sum_comp]
      _ = ∑ z : Fin q × Fin 3,
            pathEdgeCount (e i) (e j) (e r) (fourTour (e r) z.2) (e r) := by
              apply sum_congr rfl
              intro z hz
              simpa using
                pathEdgeCount_map_equiv e i j (e r) (e r) (fourTour (e r) z.2)
      _ = q * ∑ k : Fin 3,
            pathEdgeCount (e i) (e j) (e r) (fourTour (e r) k) (e r) := by
              rw [Fintype.sum_prod_type]
              simp
      _ = q * (if e i = e j then 0 else 2) := by rw [fourTour_edges]
      _ = if i = j then 0 else 2 * q := by
            simp [e.injective.eq_iff, Nat.mul_comm]
      _ = ∑ l, m i j l := (edge_count hm (2*q) (.inr ⟨hcard,rfl⟩) i j).symm

theorem triplePacking_three_or_four (r : V)
    (hcard : Fintype.card V = 3 ∨ Fintype.card V = 4) : TriplePacking r := by
  rcases hcard with hcard | hcard
  · exact triplePacking_three r hcard
  · exact triplePacking_four r hcard

#print axioms triplePacking_three
#print axioms triplePacking_four
#print axioms triplePacking_three_or_four
end
end FractionalCuts
