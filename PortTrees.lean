import PortCharges
import HalfCharges
import RepairTours

/-!
# Two disjoint trees from port charges

The port charge inequality gives a bound for two times the repair rank.
Then `round_half_charges` gives a set of edges.
From this set, `repair_pack` gives two disjoint sets of ports in `M j`.
-/

namespace RailBridge.Ports

open Finset

variable {P J : Type} [DecidableEq P] [Fintype P] [Nonempty P]
  {v t : P → P} {M : J → Finset P} {r : P} {a : P → ℕ}

theorem Charge.two_trees (hf : Frame univ v t M)
    (ha : Charge univ v t M r a) (j : J)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∃ F : Bool → Finset P, Disjoint (F false) (F true) ∧
      (∀ d, F d ⊆ M j) ∧
      (∀ d (f : P → Bool), (∀ p, f p = f (v p)) →
        (∀ p, p ∉ M j ∨ p ∈ F d → f p = f (t p)) → ∀ p q, f p = f q) ∧
      2 * (∑ d, ∑ p ∈ F d, w p) ≤ ∑ p ∈ M j, (a p : ℝ) * w p := by
  have hall := hf.connected
  let r' : Finset (P ⊕ P) → ℕ := fun X => 2 * repairRank (graph v t) (freeEdges (M j)) X
  have hr' : ∀ X Y, r' X + r' Y ≤ r' (X ∪ Y) + r' (X ∩ Y) := by
    intro X Y
    have hsup := repairRank_supermodular hall (freeEdges (M j)) X Y
    dsimp only [r']
    omega
  have hcap : ∀ e, capacity a (M j) e ≤ 2 := by
    rintro (p | p)
    · simp [capacity]
    · by_cases hp : p ∈ M j
      · simpa [capacity, hp] using ha.bound p (mem_univ _)
      · simp [capacity, hp]
  have hrank : ∀ X, 2 * r' X ≤ ∑ e ∈ X, capacity a (M j) e := by
    intro X
    have h := Charge.repair_rank hf ha j X
    dsimp only [r']
    omega
  let W : P ⊕ P → ℝ := Sum.elim (fun _ => 0) w
  obtain ⟨U, hU_rank, hU_cost⟩ := round_half_charges r' hr' (capacity a (M j)) hcap hrank W
  obtain ⟨G, hG, huse⟩ := repair_pack (I := Bool)
    (g := fun _ => graph v t) (S := fun _ => freeEdges (M j))
    (b := fun e => if e ∈ U then 1 else 0)
    (fun _ => hall) (by
      intro X
      have hcard : (∑ e ∈ X, if e ∈ U then 1 else 0) = (X ∩ U).card := by
        rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one]
      rw [hcard, Fintype.sum_bool, ← two_mul]
      exact hU_rank X)
  let F : Bool → Finset P := fun d => (M j).filter fun p => Sum.inr p ∈ G d
  refine ⟨F, ?_, fun _ => filter_subset _ _, ?_, ?_⟩
  · rw [disjoint_left]
    intro p hp0 hp1
    have hu := huse (.inr p)
    simp only [F, mem_filter] at hp0 hp1
    rw [Fintype.sum_bool] at hu
    simp only [hp0.2, hp1.2, ↓reduceIte] at hu
    split_ifs at hu <;> omega
  · intro d f hfv hft p q
    refine hG d f (fun e he => ?_) p q
    rcases e with u | u
    · exact hfv u
    · refine hft u ?_
      rcases mem_union.mp he with hfree | hgd
      · exact Or.inl (by simpa [freeEdges] using hfree)
      · by_cases hu : u ∈ M j
        · exact Or.inr (mem_filter.mpr ⟨hu, hgd⟩)
        · exact Or.inl hu
  · have hlhs : ∑ e ∈ U, W e = ∑ p : P, if Sum.inr p ∈ U then w p else 0 := by
      rw [← univ_inter U, ← sum_ite_mem, Fintype.sum_sum_type]
      simp [W]
    have hrhs : ∑ e, (capacity a (M j) e : ℝ) * W e = ∑ p ∈ M j, (a p : ℝ) * w p := by
      rw [Fintype.sum_sum_type]
      simp [capacity, W, sum_ite_mem, univ_inter]
    have hcost : ∑ d, ∑ p ∈ F d, w p ≤ ∑ e ∈ U, W e := by
      calc
        ∑ d, ∑ p ∈ F d, w p
            = ∑ d, ∑ p ∈ M j, if Sum.inr p ∈ G d then w p else 0 := by
              refine sum_congr rfl fun d _ => ?_
              simp [F, sum_filter]
        _ = ∑ p ∈ M j, ∑ d, if Sum.inr p ∈ G d then w p else 0 := sum_comm
        _ ≤ ∑ p ∈ M j, if Sum.inr p ∈ U then w p else 0 := by
              refine sum_le_sum fun p _ => ?_
              have hu := huse (.inr p)
              rw [Fintype.sum_bool] at hu ⊢
              by_cases h1 : Sum.inr p ∈ G true <;> by_cases h2 : Sum.inr p ∈ G false <;>
                by_cases h3 : Sum.inr p ∈ U <;> simp [h1, h2, h3] at hu ⊢
              exact hw p
        _ ≤ ∑ p : P, if Sum.inr p ∈ U then w p else 0 := by
              refine sum_le_univ_sum_of_nonneg fun p => ?_
              split_ifs
              · exact hw p
              · exact le_rfl
        _ = ∑ e ∈ U, W e := hlhs.symm
    linarith

#print axioms Charge.two_trees

end RailBridge.Ports
