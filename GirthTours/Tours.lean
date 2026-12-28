import GirthTours.Rows
import QuarticFactors
import RegularGraphPoint
import RepairTours

/-!
# Two tour bounds from the same factors

The first list avoids repairs on selected edges. The second
list gives equal savings on all edges before metric shortcuts.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

open TSPRealTours FractionalCuts

variable [Nontrivial V]
variable {X : Fin d → Finset E}
    (hu : ∀ e, ∃! i, e ∈ X i)
    (hX : ∀ i, Two g (X i))
variable (hall : Connected g univ)
include hu hX hall

private theorem lists (o : V) (q : ℕ) (z : E → ℕ)
    (hz : ∀ P : Finset E, q * (∑ i, repairRank g (X i) P) ≤ ∑ e ∈ P, z e) :
    ∃ a : Fin q × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) ≤ ∑ e, ((q + 2 * z e : ℕ) : ℝ) * c (g e).1 (g e).2 := by
  let S (i : Fin q × Fin d) := X i.2
  let b (e) := q + 2 * z e
  have hs (e) : copies S e = q := by
    rw [copies,Fintype.sum_prod_type]
    simp [S,covered hu]
  refine repair_tours (S := S) (b := b) o hall
    (fun i => evenState_of_deg_two (hX i.2)) (fun e => by rw [hs]; exact Nat.le_add_right _ _) ?_
  intro P
  have he (e) : (b e - copies S e) / 2 = z e := by
    rw [hs]
    unfold b
    omega
  rw [Fintype.sum_prod_type]
  simp only [he,S,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact hz P

variable (hw : Join.FactorWidth g (2 * L * (d - 1)))
include hw

theorem protected_list (hd : 2 ≤ d) (hL : 0 < L) (o : V) (Z : Finset E)
    (hz : ∀ i, (Z \ X i).card ≤ L * (d - 1)) :
    ∃ a : Fin L × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((L : ℝ) * d) ≤
        (1 + 2 / (L : ℝ)) * objective c (graphPoint (2*d) g) -
          2 * (∑ e ∈ Z, c (g e).1 (g e).2) / ((L : ℝ) * d) := by
  let z (e) := if e ∈ Z then 0 else 1
  obtain ⟨a,ha,ht⟩ := lists hu hX hall o L z (by
    intro P
    simpa [sdiff_eq_filter,card_filter,z] using protected_rank hu hX hall hw hd Z hz P)
  refine ⟨a,ha,fun c cs cz cn ct => ?_⟩
  have h := ht c cs cz cn ct
  let w (e : E) := c (g e).1 (g e).2
  have he (e) : ((L + 2 * z e : ℕ) : ℝ) * c (g e).1 (g e).2 =
      ((L : ℝ) + 2) * w e - 2 * (if e ∈ Z then w e else 0) := by
    by_cases hh : e ∈ Z <;> simp [z,w,hh]
    ring
  simp_rw [he] at h
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter] at h
  rw [graphPoint_cost _ _ _ cs,div_le_iff₀ (by positivity)]
  push_cast
  unfold w at h
  refine h.trans_eq ?_
  field_simp
  ring

theorem strict_list (hd : 2 ≤ d) (hL : 0 < L) (hn : L ≤ Fintype.card V) (o : V) :
    ∃ a : Fin (Fintype.card V * L) × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((Fintype.card V : ℝ) * L * d) ≤
        (1 + 2 / (L : ℝ) - 2 / (Fintype.card V : ℝ)) * objective c (graphPoint (2*d) g) := by
  obtain ⟨a,ha,ht⟩ := lists hu hX hall o (Fintype.card V * L) (fun _ => Fintype.card V - L)
    (by intro P; rw [sum_const,smul_eq_mul,mul_comm P.card]; exact uniform_rank hu hX hall hw hd P)
  refine ⟨a,ha,fun c cs cz cn ct => ?_⟩
  have h := ht c cs cz cn ct
  rw [← mul_sum] at h
  rw [graphPoint_cost _ _ _ cs,div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn]
  push_cast
  field_simp
  ring

#print axioms protected_list
#print axioms strict_list

end
end RailBridge.GirthTours
