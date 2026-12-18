import ParityTour
import ZigzagConnector

/-!
# Copies of rail edges

This file expands each rail into its consecutive edges.
-/

namespace RailBridge

open Finset RailMixture

noncomputable section

variable {I V : Type}

theorem line_nonneg (c : V → V → ℝ) (hn : ∀ a b, 0 ≤ c a b) :
    ∀ K : List V, 0 ≤ line c K
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: K => add_nonneg (hn a b) (line_nonneg c hn (b :: K))

/-- The consecutive edges of a family of rails. -/
abbrev RailEdge (L : I → List V) := Σ i : I, Fin ((L i).length - 1)

/-- The endpoints of one consecutive rail edge. -/
def railEnds (L : I → List V) (e : RailEdge L) : V × V :=
  ((L e.1).get ⟨e.2, by omega⟩, (L e.1).get ⟨e.2 + 1, by omega⟩)

private theorem sum_adjacent (c : V → V → ℝ) : ∀ K : List V,
    (∑ j : Fin (K.length - 1),
      c (K.get ⟨j, by omega⟩) (K.get ⟨j + 1, by omega⟩)) = line c K := by
  intro K
  induction K with
  | nil => simp [line]
  | cons a K ih =>
      cases K with
      | nil => simp [line]
      | cons b K =>
          change (∑ j : Fin (K.length + 1),
            c ((a :: b :: K).get ⟨j, by
                change j.val < K.length + 2
                omega⟩)
              ((a :: b :: K).get ⟨j + 1, by
                change j.val + 1 < K.length + 2
                omega⟩)) = _
          rw [Fin.sum_univ_succ]
          simp only [List.get_cons_zero, Fin.val_zero, zero_add, List.get_cons_succ,
            Fin.val_succ, line]
          congr 1

/-- A selected set of rails expands to the sum of its line costs. -/
theorem sum_railEdges [Fintype I] [DecidableEq I]
    (L : I → List V) (c : V → V → ℝ) (S : Finset I) :
    (∑ e : RailEdge L,
      if e.1 ∈ S then c (railEnds L e).1 (railEnds L e).2 else 0) =
      ∑ i ∈ S, line c (L i) := by
  classical
  rw [Fintype.sum_sigma]
  calc
    (∑ i, ∑ j, if i ∈ S then
        c (railEnds L ⟨i, j⟩).1 (railEnds L ⟨i, j⟩).2 else 0) =
        ∑ i, if i ∈ S then line c (L i) else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ S
          · simp only [hi, if_true]
            simpa only [railEnds] using sum_adjacent c (L i)
          · simp [hi]
    _ = ∑ i ∈ S, line c (L i) := by simp

private theorem sum_adjacent_endpoints (f : V → ZMod 2) (r : V) : ∀ K : List V,
    2 ≤ K.length →
    (∑ j : Fin (K.length - 1),
      (f (K.get ⟨j, by omega⟩) + f (K.get ⟨j + 1, by omega⟩))) =
      f (K.headD r) + f (K.getLast?.getD r) := by
  intro K hK
  induction K with
  | nil => simp at hK
  | cons a K ih =>
      cases K with
      | nil => simp at hK
      | cons b K =>
          change (∑ j : Fin (K.length + 1),
            (f ((a :: b :: K).get ⟨j, by
                change j.val < K.length + 2
                omega⟩) +
              f ((a :: b :: K).get ⟨j + 1, by
                change j.val + 1 < K.length + 2
                omega⟩))) = _
          rw [Fin.sum_univ_succ]
          simp only [List.get_cons_zero, Fin.val_zero, zero_add, List.get_cons_succ,
            Fin.val_succ, List.headD_cons]
          by_cases hlen : 2 ≤ (b :: K).length
          · have hsum : (∑ x : Fin K.length,
                (f ((b :: K).get ⟨x.val, by simp; exact Nat.lt.step x.isLt⟩) +
                  f (K.get ⟨x.val, x.isLt⟩))) =
                f ((b :: K).headD r) + f ((b :: K).getLast?.getD r) := by
                simpa using ih hlen
            rw [hsum]
            have hdouble (z : ZMod 2) : z + z = 0 := by
              calc
                z + z = 2 * z := by ring
                _ = 0 := by
                  have htwo : (2 : ZMod 2) = 0 := by decide
                  rw [htwo, zero_mul]
            change f a + f b + (f b + f ((b :: K).getLast?.getD r)) =
              f a + f ((b :: K).getLast?.getD r)
            rw [show f a + f b + (f b + f ((b :: K).getLast?.getD r)) =
              f a + (f b + f b) + f ((b :: K).getLast?.getD r) by ring]
            rw [hdouble]
            simp
          · have hKnil : K = [] := by
              cases K <;> simp_all
            subst K
            simp

/-- Internal rail vertices cancel in each parity sum. -/
theorem sum_railEdges_parity [Fintype I] [DecidableEq I]
    (L : I → List V) (f : V → ZMod 2)
    (hL : ∀ i, 2 ≤ (L i).length) (r : V) (S : Finset I) :
    (∑ e : RailEdge L, if e.1 ∈ S then
      f (railEnds L e).1 + f (railEnds L e).2 else 0) =
      ∑ i ∈ S, (f ((L i).headD r) + f ((L i).getLast?.getD r)) := by
  classical
  rw [Fintype.sum_sigma]
  calc
    (∑ i, ∑ j, if i ∈ S then
        f (railEnds L ⟨i, j⟩).1 + f (railEnds L ⟨i, j⟩).2 else 0) =
        ∑ i, if i ∈ S then
          f ((L i).headD r) + f ((L i).getLast?.getD r) else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ S
          · simp only [hi, if_true]
            simpa only [railEnds] using sum_adjacent_endpoints f r (L i) (hL i)
          · simp [hi]
    _ = ∑ i ∈ S, (f ((L i).headD r) + f ((L i).getLast?.getD r)) := by simp

private theorem equal_head_of_chain (f : V → Bool) (r : V) (K : List V) :
    (∀ j : Fin (K.length - 1),
      f (K.get ⟨j, by omega⟩) = f (K.get ⟨j + 1, by omega⟩)) →
    ∀ v ∈ K, f v = f (K.headD r) := by
  intro h v hv
  have hchain : K.Chain' (fun a b ↦ f a = f b) := by
    rw [List.chain'_iff_get]
    intro i hi
    exact h ⟨i, hi⟩
  have hmap : (K.map f).Chain' (fun a b ↦ a = b) :=
    (List.chain'_map f).mpr hchain
  cases K with
  | nil => simp at hv
  | cons a K =>
      have hrep : (a :: K).map f = List.replicate (a :: K).length (f a) :=
        by simpa using List.chain'_eq_iff_eq_replicate.mp hmap (f a) (by simp)
      have hmem : f v ∈ (a :: K).map f := List.mem_map.mpr ⟨v, hv, rfl⟩
      rw [hrep] at hmem
      simpa using hmem

/-- Equality on each rail edge implies equality with the rail head. -/
theorem eq_head_of_eq_railEnds (L : I → List V) (f : V → Bool) (r : V)
    (h : ∀ e : RailEdge L, f (railEnds L e).1 = f (railEnds L e).2) :
    ∀ i v, v ∈ L i → f v = f ((L i).headD r) := by
  intro i v hv
  apply equal_head_of_chain f r (L i) _ v hv
  intro j
  exact h ⟨i, j⟩

#print axioms sum_railEdges
#print axioms sum_railEdges_parity
#print axioms eq_head_of_eq_railEnds

end
end RailBridge
