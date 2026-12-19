import RetargetPath
import ParityTour

/-!
# Endpoint repair on a cycle of blocks

A cycle of connected blocks with one endpoint mismatch at block `b` gives a metric tour.
A subset of edges in block `b` removes the parity defect at `b`.
The tour cost is not more than the sum of all block edges, all bridge edges, and one copy of block `b`.
-/

namespace RailBridge

open Finset

/-- Give a metric tour on a cycle of blocks with a maximum of one endpoint mismatch at block `b`.
The tour cost is not more than the sum of all block edges, all bridge edges, and the edges of block `b`. -/
theorem repair_ring {n : ℕ} [NeZero n] {V : Type} {E : Fin n → Type}
    [Fintype V] [DecidableEq V] [Nontrivial V]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (r : V) (b : Fin n) (block : V → Fin n) (L R Q : Fin n → V) (g : ∀ i, E i → V × V)
    (hR : ∀ i, block (R i) = i) (hQ : ∀ i, block (Q i) = i + 1)
    (he : ∀ i (f : V → ZMod 2), (∑ e, (f (g i e).1 + f (g i e).2)) = f (L i) + f (R i))
    (hc : ∀ i (f : V → Bool), (∀ e, f (g i e).1 = f (g i e).2) → ∀ v, block v = i → f (L i) = f v)
    (hmatch : ∀ i, i + 1 ≠ b → Q i = L (i + 1)) :
    ∃ l, TSPRealTours.IsTour r l ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v w, c u w ≤ c u v + c v w) →
        TSPRealTours.pathCost c r l r ≤
          (∑ i, ((∑ e, c (g i e).1 (g i e).2) + c (R i) (Q i))) +
            ∑ e, c (g b e).1 (g b e).2 := by
  have hQb : block (Q (b - 1)) = b := by
    rw [hQ (b - 1), sub_add_cancel]
  obtain ⟨S, hS⟩ :=
    retarget_path (g b) (L b) (Q (b - 1)) fun f hf => hc b f hf (Q (b - 1)) hQb
  let ends : (Σ i, E i) ⊕ Fin n ⊕ {e // e ∈ S} → V × V
    | .inl ⟨i, e⟩ => g i e
    | .inr (.inl i) => (R i, Q i)
    | .inr (.inr e) => g b e.1
  have heven (f : V → ZMod 2) :
      (∑ e : (Σ i, E i) ⊕ Fin n ⊕ {e // e ∈ S}, (f (ends e).1 + f (ends e).2)) = 0 := by
    have hshift : (∑ i : Fin n, f (L i)) = ∑ i : Fin n, f (L (i + 1)) :=
      (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => f (L i))).symm
    have hmain :
        (∑ i : Fin n, (f (L i) + f (R i))) + (∑ i : Fin n, (f (R i) + f (Q i))) =
          f (L b) + f (Q (b - 1)) := by
      calc
        (∑ i : Fin n, (f (L i) + f (R i))) + (∑ i : Fin n, (f (R i) + f (Q i)))
            = ∑ i : Fin n, ((f (L i) + f (R i)) + (f (R i) + f (Q i))) := by
              rw [← sum_add_distrib]
        _ = ∑ i : Fin n, (f (L i) + f (Q i)) := by
              refine sum_congr rfl fun i _ => ?_
              calc
                f (L i) + f (R i) + (f (R i) + f (Q i))
                    = f (L i) + (f (R i) + f (R i)) + f (Q i) := by ac_rfl
                _ = f (L i) + f (Q i) := by rw [zmod_two_double, add_zero]
        _ = (∑ i : Fin n, f (L i)) + ∑ i : Fin n, f (Q i) := by
              rw [sum_add_distrib]
        _ = (∑ i : Fin n, f (L (i + 1))) + ∑ i : Fin n, f (Q i) := by
              rw [hshift]
        _ = ∑ i : Fin n, (f (L (i + 1)) + f (Q i)) := by
              rw [← sum_add_distrib]
        _ = f (L (b - 1 + 1)) + f (Q (b - 1)) := by
              refine sum_eq_single (b - 1) ?_ (by simp)
              intro i _ hi
              have hne : i + 1 ≠ b := fun h => hi (eq_sub_of_add_eq h)
              rw [hmatch i hne, zmod_two_double]
        _ = f (L b) + f (Q (b - 1)) := by
              rw [sub_add_cancel]
    have hextra : (∑ e : {e // e ∈ S}, (f (g b e.1).1 + f (g b e.1).2)) =
        f (L b) + f (Q (b - 1)) := by
      rw [Finset.sum_coe_sort S (fun e => f (g b e).1 + f (g b e).2), hS f]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, ends]
    rw [← add_assoc]
    have hblocks :
        (∑ i : Fin n, ∑ e : E i, (f (g i e).1 + f (g i e).2)) =
          ∑ i : Fin n, (f (L i) + f (R i)) :=
      sum_congr rfl fun i _ => he i f
    rw [hblocks, hmain, hextra, zmod_two_double]
  have hconn (f : V → Bool)
      (hf : ∀ e : (Σ i, E i) ⊕ Fin n ⊕ {e // e ∈ S}, f (ends e).1 = f (ends e).2) :
      ∀ u v : V, f u = f v := by
    have hblock (i : Fin n) (v : V) (hv : block v = i) : f (L i) = f v :=
      hc i f (fun e => hf (.inl ⟨i, e⟩)) v hv
    have hstep (i : Fin n) : f (L i) = f (L (i + 1)) := by
      calc
        f (L i) = f (R i) := hblock i (R i) (hR i)
        _ = f (Q i) := hf (.inr (.inl i))
        _ = f (L (i + 1)) := (hblock (i + 1) (Q i) (hQ i)).symm
    have hnat (k : ℕ) : f (L (k : Fin n)) = f (L 0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        push_cast
        exact (hstep (k : Fin n)).symm.trans ih
    have hall (v : V) : f v = f (L 0) := by
      calc
        f v = f (L (block v)) := (hblock (block v) v rfl).symm
        _ = f (L ((block v).val : Fin n)) := by simp
        _ = f (L 0) := hnat (block v).val
    intro u v
    exact (hall u).trans (hall v).symm
  obtain ⟨l, hl, hcost⟩ := parity_tour r ends heven hconn
  refine ⟨l, hl, fun c hc_sym h0 htri => (hcost c hc_sym h0 htri).trans ?_⟩
  have hnonneg (u v : V) : 0 ≤ c u v := by
    have h := htri u v u
    rw [h0, hc_sym v u] at h
    linarith
  have hsub : (∑ e ∈ S, c (g b e).1 (g b e).2) ≤ ∑ e : E b, c (g b e).1 (g b e).2 :=
    sum_le_univ_sum_of_nonneg fun e => hnonneg (g b e).1 (g b e).2
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, ends]
  rw [Finset.sum_coe_sort S (fun e => c (g b e).1 (g b e).2), ← add_assoc, ← sum_add_distrib]
  linarith

#print axioms repair_ring

end RailBridge
