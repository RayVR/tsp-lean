import GateRing

/-!
# Four-edge connectivity of the gate ring graph

The proof divides all edges into two long rings and nine short cycles.
Each vertex is in one ring and one short cycle.
Each ring and each short cycle have a common vertex.
If a cut has less than four boundary edges, the map is constant.
-/

namespace GateRing

open Finset RailBridge

private def arc (s : Bool) (i : I) : List V :=
  if s then [(i, 3), (i, 1), (i, 12), (i, 13), (i, 14), (i, 15), (i, 5), (i, 7)]
  else [(i, 2), (i, 0), (i, 8), (i, 9), (i, 10), (i, 11), (i, 4), (i, 6)]

private def ring (s : Bool) : List V :=
  arc s 0 ++ arc s 1 ++ arc s 2 ++ [(0, if s then 3 else 2)]

private def band : I × Fin 3 → List V
  | (i, 0) => [(i, 0), (i, 8), (i, 9), (i, 10), (i, 11), (i, 4),
               (i, 5), (i, 15), (i, 14), (i, 13), (i, 12), (i, 1), (i, 0)]
  | (i, 1) => [(i, 2), (i, 3), (i, 2)]
  | (i, 2) => [(i, 6), (i, 7), (i, 6)]

private def sideOf (v : V) : Bool :=
  ![false, true, false, true, false, true, false, true,
    false, false, false, false, true, true, true, true] v.2

private def bandOf (v : V) : I × Fin 3 :=
  (v.1, ![0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] v.2)

private def cross (s : Bool) : I × Fin 3 → V
  | (i, 0) => (i, if s then 1 else 0)
  | (i, 1) => (i, if s then 3 else 2)
  | (i, 2) => (i, if s then 7 else 6)

private lemma jump_eq_ite (a b : Bool) : jump a b = if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> rfl

private lemma jump_swap (f : V → Bool) {i : I} {a b : Fin 16} (_ : b < a) :
    jump (f (i, a)) (f (i, b)) = jump (f (i, b)) (f (i, a)) := by
  cases f (i, a) <;> cases f (i, b) <;> rfl

private lemma ring_cut (f : V → Bool) (s : Bool) :
    PathSubtour.listCut f (ring s) =
      ∑ i : I, PathSubtour.listCut f (arc s i ++ [(i + 1, if s then 3 else 2)]) := by
  have h0 : (0 : I) + 1 = 1 := by decide
  have h1 : (1 : I) + 1 = 2 := by decide
  have h2 : (2 : I) + 1 = 0 := by decide
  cases s <;>
    simp [ring, arc, Fin.sum_univ_three, h0, h1, h2, PathSubtour.listCut, add_assoc]

private lemma cell_cut (f : V → Bool) (i : I) :
    (∑ j : Fin 32, jump (f (cell i j).1) (f (cell i j).2)) =
      PathSubtour.listCut f (arc false i ++ [(i + 1, 2)]) +
      PathSubtour.listCut f (arc true i ++ [(i + 1, 3)]) +
      ∑ t : Fin 3, PathSubtour.listCut f (band (i, t)) := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cell, arc, band,
    PathSubtour.listCut, Matrix.cons_val_zero, Matrix.cons_val_succ,
    List.cons_append, List.nil_append, ite_true, ite_false, Bool.false_eq_true,
    ← jump_eq_ite, add_zero]
  simp (discharger := decide) only [jump_swap]
  omega

private lemma boundary_eq (f : V → Bool) :
    boundary edge f =
      (∑ s : Bool, PathSubtour.listCut f (ring s)) +
      ∑ k : I × Fin 3, PathSubtour.listCut f (band k) := by
  unfold boundary edge
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ring_cut, ring_cut,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_true, ite_false, Bool.false_eq_true, cell_cut]
  omega

private lemma const_of_closed {f : V → Bool} {L : List V} (hL : L ≠ [])
    (hcl : L.head hL = L.getLast hL) (hlt : PathSubtour.listCut f L < 2)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) : f u = f v := by
  have heq : ∀ z ∈ L, f z = f (L.head hL) := fun z hz => by
    by_contra hne
    have h2 := PathSubtour.two_le_listCut_of_mem_ne_head f L hL (congrArg f hcl) ⟨z, hz, hne⟩
    omega
  exact (heq u hu).trans (heq v hv).symm

private lemma ring_ne : ∀ s, ring s ≠ [] := by decide
private lemma ring_cl : ∀ s, (ring s).head (ring_ne s) = (ring s).getLast (ring_ne s) := by decide
private lemma band_ne : ∀ k, band k ≠ [] := by decide
private lemma band_cl : ∀ k, (band k).head (band_ne k) = (band k).getLast (band_ne k) := by decide
private lemma mem_ring : ∀ v : V, v ∈ ring (sideOf v) := by decide
private lemma mem_band : ∀ v : V, v ∈ band (bandOf v) := by decide
private lemma cross_mem_ring : ∀ s k, cross s k ∈ ring s := by decide
private lemma cross_mem_band : ∀ s k, cross s k ∈ band k := by decide

/-- Each nonconstant Boolean map on `V` has a boundary of four or more edges. -/
theorem four_cut (f : V → Bool) (hf : PathSubtour.Nonconstant f) : 4 ≤ boundary edge f := by
  by_contra hlt
  have hsum :
      PathSubtour.listCut f (ring false) + PathSubtour.listCut f (ring true) +
        ∑ k : I × Fin 3, PathSubtour.listCut f (band k) < 4 := by
    have h := boundary_eq f
    rw [Fintype.sum_bool] at h
    omega
  have hconst : ∃ c : Bool, ∀ v : V, f v = c := by
    by_cases hr : ∃ s : Bool, 2 ≤ PathSubtour.listCut f (ring s)
    · obtain ⟨s, hs⟩ := hr
      refine ⟨f (cross (!s) (0, 0)), fun v => ?_⟩
      have hother : PathSubtour.listCut f (ring (!s)) < 2 := by
        cases s <;> simp only [Bool.not_false, Bool.not_true] <;> omega
      have hb : PathSubtour.listCut f (band (bandOf v)) < 2 := by
        have hle := Finset.single_le_sum (f := fun k => PathSubtour.listCut f (band k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (bandOf v))
        dsimp only at hle
        cases s <;> omega
      exact (const_of_closed (band_ne _) (band_cl _) hb (mem_band v)
        (cross_mem_band (!s) _)).trans
        (const_of_closed (ring_ne _) (ring_cl _) hother
          (cross_mem_ring (!s) _) (cross_mem_ring (!s) (0, 0)))
    · push_neg at hr
      have hpair : PathSubtour.listCut f (band (0, 1)) +
          PathSubtour.listCut f (band (0, 2)) < 4 := by
        have hle : ∑ k ∈ ({(0, 1), (0, 2)} : Finset (I × Fin 3)),
            PathSubtour.listCut f (band k) ≤
            ∑ k : I × Fin 3, PathSubtour.listCut f (band k) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair (by decide)] at hle
        omega
      have hk : ∃ k : I × Fin 3, PathSubtour.listCut f (band k) < 2 := by
        by_cases hk1 : PathSubtour.listCut f (band (0, 1)) < 2
        · exact ⟨(0, 1), hk1⟩
        · exact ⟨(0, 2), by omega⟩
      obtain ⟨k, hbk⟩ := hk
      refine ⟨f (cross false k), fun v => ?_⟩
      have hstep : f v = f (cross (sideOf v) k) :=
        const_of_closed (ring_ne _) (ring_cl _) (hr _) (mem_ring v) (cross_mem_ring _ k)
      cases hs : sideOf v
      · simpa [hs] using hstep
      · rw [hs] at hstep
        exact hstep.trans (const_of_closed (band_ne k) (band_cl k) hbk
          (cross_mem_band true k) (cross_mem_band false k))
  obtain ⟨c, hc⟩ := hconst
  obtain ⟨u, v, huv⟩ := hf
  exact huv ((hc u).trans (hc v).symm)

#print axioms four_cut

end GateRing
