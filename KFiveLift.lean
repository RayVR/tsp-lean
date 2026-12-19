import KFiveCounts

/-!
# Extension of a boundary law through a complete graph on five vertices

The root has one edge to each of four children. Its four parities have the specified law.
The internal edges connect the children without the root, even if all root bits are zero.
-/

namespace CutParityLaw.KFive

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω]

/-- A distribution of connected internal multigraphs with the specified boundary. -/
structure Extension (w : Fin 4 → Bool → ℝ) (μ : Ω → ℝ)
    (r : Ω → Pattern) (m : Ω → Fin 4 → Fin 4 → ℕ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1
  root : Projects μ r w
  symm : ∀ x i j, m x i j = m x j i
  loopless : ∀ x i, m x i i = 0
  limit : ∀ x i j, m x i j ≤ 2
  conn : ∀ x (f : Fin 4 → Bool), (∃ i j, f i ≠ f j) →
    ∃ i j, 0 < m x i j ∧ f i ≠ f j
  even : ∀ x i, Even ((parity (r x) i).toNat + ∑ j, m x i j)
  cost : ∀ i j, ∑ x, μ x * (m x i j : ℝ) ≤ 7 / 12

/-- Each of the six pairs is the odd pair with probability one sixth. -/
def UniformChildren (μ : Ω → ℝ) (r : Ω → Pattern) (m : Ω → Fin 4 → Fin 4 → ℕ) : Prop :=
  ∀ i s b, (∑ x, if ∀ j, child (r x) (m x) i j = stateBit s b j
    then μ x else 0) = corner 0 s b

private theorem even_degree (k : Fin 3) (x : Sample) (i : Fin 4) :
    Even ((parity (parent k x) i).toNat + ∑ j, uses k x i j) := by
  rw [Nat.even_iff,Fin.sum_univ_four]
  decide +revert

private theorem mix_event (a : Fin 3 → ℝ) (P : Fin 3 → Sample → Prop)
    [∀ k, DecidablePred (P k)] (z : Fin 3 → ℝ)
    (h : ∀ k, (∑ x, if P k x then (1 : ℝ) else 0) = 24 * z k) :
    (∑ y : Fin 3 × Sample, if P y.1 y.2 then a y.1 / 24 else 0) = ∑ k, a k * z k := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  calc
    _ = a k / 24 * ∑ x, if P k x then (1 : ℝ) else 0 := by
      rw [mul_sum]
      simp [mul_ite]
    _ = a k * z k := by rw [h]; ring

/-- Each admissible boundary has an extension with the same output law at all four children. -/
theorem lift {w : Fin 4 → Bool → ℝ}
    (hw : Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3) :
    ∃ (μ : Fin 3 × Sample → ℝ) (r : Fin 3 × Sample → Pattern)
        (m : Fin 3 × Sample → Fin 4 → Fin 4 → ℕ),
      Extension w μ r m ∧ UniformChildren μ r m ∧
      ∀ x i, (∑ j, (child (r x) (m x) i j).toNat) = 2 := by
  obtain ⟨a,b,c,ha,hb,hc,hs,hw⟩ := triangle_iff.mp hw
  let d : Fin 3 → ℝ := ![a,b,c]
  have hd (k) : 0 ≤ d k := by fin_cases k <;> assumption
  have ht : ∑ k, d k = 1 := by rw [Fin.sum_univ_three]; exact hs
  let μ : Fin 3 × Sample → ℝ := fun y => d y.1 / 24
  refine ⟨μ,fun y => parent y.1 y.2,fun y => uses y.1 y.2,?_,?_,
    fun y => two_odd y.1 y.2⟩
  · refine ⟨fun y => div_nonneg (hd y.1) (by norm_num),?_,?_,
      fun y => symmetric y.1 y.2,fun y => no_loops y.1 y.2,
      fun y => at_most_two y.1 y.2,fun y => connected y.1 y.2,
      fun y => even_degree y.1 y.2,?_⟩
    · have he : Fintype.card Sample = 24 := by simp [Sample]
      simp [Fintype.sum_prod_type,μ,he,Finset.sum_const]
      rw [← mul_sum,← sum_div,ht]
      norm_num
    · intro s t
      rw [mix_event d (fun k x => parent k x = (s,t)) (fun k => corner k s t)
        (fun k => parent_count k s t),Fin.sum_univ_three]
      exact (hw s t).symm
    · intro i j
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ k, d k / 24 * 14 := by
          apply sum_le_sum
          intro k _
          dsimp [μ]
          rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (hd k) (by norm_num))
          exact_mod_cast load k i j
        _ = _ := by rw [← sum_mul,← sum_div,ht]; norm_num
  · intro i s t
    rw [mix_event d (fun k x => ∀ j, child (parent k x) (uses k x) i j = stateBit s t j)
      (fun _ => corner 0 s t) (fun k => child_count k i s t),← sum_mul,ht,one_mul]

#print axioms lift

end
end CutParityLaw.KFive
