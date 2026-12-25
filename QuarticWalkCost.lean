import PairBase
import RegularGraphPoint

/-!
# Quartic graph points and walk prices

Star double counts give the regularity, positive visits, and potential price identities.
-/

namespace RailBridge.Paired

open Finset FractionalCuts

noncomputable section

variable {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] {g : D → V × V}

private theorem edge_sum_of_star {M : Type} [AddCommMonoid M] (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (f : V → M) (e : D) :
    f (g e).1 + f (g e).2 =
      ∑ v : V, if e ∈ star g v then f v else 0 := by
  have hpoint (v : V) :
      (if e ∈ star g v then f v else 0) =
        (if (g e).1 = v then f v else 0) + (if (g e).2 = v then f v else 0) := by
    by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v
    · exact absurd (h₁.trans h₂.symm) (hloop e)
    · simp [star,h₁,h₂]
    · simp [star,h₁,h₂]
    · simp [star,h₁,h₂]
  simp_rw [hpoint,sum_add_distrib]
  simp

theorem Quartic.regular (hg : Quartic g) (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (f : V → ℕ) : (∑ e, (f (g e).1 + f (g e).2)) = 4 * ∑ v, f v := by
  calc
    (∑ e, (f (g e).1 + f (g e).2)) =
        ∑ e, ∑ v : V, if e ∈ star g v then f v else 0 := by
          apply sum_congr rfl
          intro e _
          exact edge_sum_of_star hloop f e
    _ = ∑ v : V, ∑ e, if e ∈ star g v then f v else 0 := by
          rw [sum_comm]
    _ = ∑ v : V, 4 * f v := by
          apply sum_congr rfl
          intro v _
          rw [← sum_filter]
          simp only [filter_mem_eq_inter,univ_inter]
          rw [sum_const,hg.degree v]
          norm_num
    _ = 4 * ∑ v, f v := by rw [mul_sum]

/-- A loopless quartic graph gives a feasible half-integral subtour point. -/
theorem Quartic.feasible (hg : Quartic g) (hloop : ∀ e, (g e).1 ≠ (g e).2) :
    SubtourFeasible (graphPoint 4 g) :=
  graphPoint_feasible 4 (by omega) g hloop (hg.regular hloop) hg.cuts

omit [DecidableEq D] in
/-- Each vertex of a connected spanning even walk has degree two or more. -/
theorem visit_lower [Nontrivial V] {x : D → ℕ}
    (hc : Connected g (univ.filter fun e => 0 < x e))
    (he : ∀ v, Even (∑ e ∈ star g v, x e)) (v : V) :
    2 ≤ ∑ e ∈ star g v, x e := by
  by_contra htwo
  obtain ⟨k,hk⟩ := he v
  have hzero : (∑ e ∈ star g v, x e) = 0 := by omega
  let b : V → Bool := fun u => decide (u = v)
  have hb : ∀ e ∈ univ.filter (fun e => 0 < x e),
      b (g e).1 = b (g e).2 := by
    intro e hee
    have hx : 0 < x e := (mem_filter.mp hee).2
    by_contra hne
    have hstar : e ∈ star g v := by
      simpa [b,star] using hne
    have hle : x e ≤ ∑ d ∈ star g v, x d :=
      single_le_sum (fun d _ => Nat.zero_le (x d)) hstar
    omega
  obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card Fintype.one_lt_card v
  have hconst := hc b hb v u
  simp [b,hu] at hconst

/-- Potential prices equal the star visit prices. -/
theorem price_visits (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (x : D → ℕ) (p : V → ℝ) :
    (∑ e, (x e : ℝ) * (p (g e).1 + p (g e).2)) =
      ∑ v, ((∑ e ∈ star g v, x e : ℕ) : ℝ) * p v := by
  have hedge (e : D) :
      (x e : ℝ) * (p (g e).1 + p (g e).2) =
        ∑ v : V, if e ∈ star g v then (x e : ℝ) * p v else 0 := by
    rw [mul_add]
    exact edge_sum_of_star hloop (fun v => (x e : ℝ) * p v) e
  calc
    (∑ e, (x e : ℝ) * (p (g e).1 + p (g e).2)) =
        ∑ e, ∑ v : V, if e ∈ star g v then (x e : ℝ) * p v else 0 := by
          apply sum_congr rfl
          intro e _
          exact hedge e
    _ = ∑ v : V, ∑ e, if e ∈ star g v then (x e : ℝ) * p v else 0 := by
          rw [sum_comm]
    _ = ∑ v, ((∑ e ∈ star g v, x e : ℕ) : ℝ) * p v := by
          apply sum_congr rfl
          intro v _
          rw [← sum_filter]
          simp only [filter_mem_eq_inter,univ_inter]
          rw [Nat.cast_sum,sum_mul]

#print axioms Quartic.feasible
#print axioms visit_lower
#print axioms price_visits

end
end RailBridge.Paired
