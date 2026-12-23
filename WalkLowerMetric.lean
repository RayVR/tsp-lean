import PairBase
import CycleMidpoint.Blocks
import ParityCompression

/-!
# Metrics from even walk costs

A shortest-path metric compresses each tour to a connected spanning even walk.
The walk uses natural edge multiplicities and costs no more than the tour.
-/

namespace RailBridge.Paired

open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]

omit [Fintype V] in
/-- Turn an even edge set and its doubled edges into natural multiplicities.
The walk preserves each edge price. -/
theorem walk_multiplicities {g : E → V × V} {S F : Finset E}
    (he : EvenState g S) (hconn : Connected g (S ∪ F)) :
    ∃ x : E → ℕ, Connected g (univ.filter fun e => 0 < x e) ∧
      (∀ v, Even (∑ e ∈ star g v, x e)) ∧
      ∀ w : E → ℝ, (∑ e, (x e : ℝ) * w e) = (∑ e ∈ S, w e) + 2 * ∑ e ∈ F, w e := by
  let x : E → ℕ := fun e =>
    (if e ∈ S then 1 else 0) + 2 * (if e ∈ F then 1 else 0)
  have hsupp : (univ.filter fun e => 0 < x e) = S ∪ F := by
    ext e
    simp only [mem_filter,mem_univ,true_and,mem_union,x]
    by_cases hs : e ∈ S <;> by_cases hf : e ∈ F <;> simp [hs,hf]
  have heven (v : V) : Even (∑ e ∈ star g v, x e) := by
    have hcount (A : Finset E) :
        (∑ e ∈ star g v, if e ∈ A then 1 else 0) = (A ∩ star g v).card := by
      symm
      rw [inter_comm,← filter_mem_eq_inter,card_eq_sum_ones,sum_filter]
    have hsum : (∑ e ∈ star g v, x e) =
        (S ∩ star g v).card + 2 * (F ∩ star g v).card := by
      simp only [x,sum_add_distrib]
      rw [← Finset.mul_sum,hcount S,hcount F]
    obtain ⟨k,hk⟩ := CycleMidpoint.degree_even he v
    rw [hsum,hk]
    exact ⟨k + (F ∩ star g v).card,by omega⟩
  refine ⟨x,hsupp.symm ▸ hconn,heven,?_⟩
  intro w
  have hprice (A : Finset E) :
      (∑ e, (if e ∈ A then (1 : ℝ) else 0) * w e) = ∑ e ∈ A, w e := by
    rw [← univ_inter A,← filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ A <;> simp [he]
  simp only [x,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Nat.cast_mul,add_mul,mul_assoc,sum_add_distrib]
  rw [hprice S,← mul_sum,hprice F]
  norm_num

#print axioms walk_multiplicities

/-- Each tour gives a connected even walk for the same metric. -/
theorem walk_metric (g : E → V × V)
    (hall : Connected g univ) (r : V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ c : V → V → ℝ,
      (∀ u v, c u v = c v u) ∧
      (∀ u, c u u = 0) ∧
      (∀ u v, 0 ≤ c u v) ∧
      (∀ u v z, c u z ≤ c u v + c v z) ∧
      (∀ e, c (g e).1 (g e).2 ≤ w e) ∧
      ∀ l, IsTour r l → ∃ x : E → ℕ,
        Connected g (univ.filter fun e => 0 < x e) ∧
        (∀ v, Even (∑ e ∈ star g v, x e)) ∧
        (∑ e, (x e : ℝ) * w e) ≤ pathCost c r l r := by
  obtain ⟨c,hsym,hdiag,hnonneg,htri,hedge,htour⟩ :=
    parity_compression g hall r w hw
  refine ⟨c,hsym,hdiag,hnonneg,htri,hedge,fun l hl => ?_⟩
  obtain ⟨S,F,he,hconn,hcost⟩ := htour l hl
  obtain ⟨x,hx,hpar,hprice⟩ := walk_multiplicities he hconn
  exact ⟨x,hx,hpar,(hprice w).trans_le hcost⟩

#print axioms walk_metric

end
end RailBridge.Paired
