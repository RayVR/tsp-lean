import PathSystems

/-!
Each path pricing formula uses one copy of each unordered edge.
For unit costs, the number of cities minus one gives a lower bound.
-/

namespace PathSystems
open Finset StandardSA StandardSOS LiteralLifting

variable {V : Type} [Fintype V] [LinearOrder V]

private theorem incident_cost (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (y : Finset (Edge V) → ℝ) (i : V) :
    ∑ j, c i j * projection y i j =
      ∑ a ∈ incidentEdges i, c a.1.1 a.1.2 * y {a} := by
  rw [← sum_incidentEdges (g := fun p : V × V => c p.1 p.2 * projection y p.1 p.2)
      (fun j => by simp only [projection,hs j i,SALifting.value_swap y ∅ [] j i])
      (by simp [projection,value])]
  apply sum_congr rfl
  intro a _
  simp [ordered,projection,value,a.2,eval]

private theorem total_incidence (e : Edge V) (x : ℝ) :
    (∑ i, if e ∈ incidentEdges i then x else 0) = 2*x := by
  have he (i) : (if e ∈ incidentEdges i then x else 0) =
      (if e.1.1 = i then x else 0) + (if e.1.2 = i then x else 0) := by
    by_cases hi : e.1.1 = i
    · have hne : e.1.2 ≠ i := fun h => e.2.ne (hi.trans h.symm)
      simp [incidentEdges,hi,hne]
    · simp [incidentEdges,hi]
  simp_rw [he,sum_add_distrib]
  simp [two_mul]

/-- The cost has one term for each unordered edge. -/
theorem unordered_objective (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (y : Finset (Edge V) → ℝ) :
    objective c (projection y) = ∑ a : Edge V, c a.1.1 a.1.2 * y {a} := by
  let C (a : Edge V) := c a.1.1 a.1.2 * y {a}
  have h (i : V) :
      ∑ j, c i j * projection y i j =
      ∑ a : Edge V, if a ∈ incidentEdges i then C a else 0 := by
    rw [incident_cost c hs,← sum_filter]
    simp [C]
  unfold objective
  simp_rw [h]
  rw [sum_comm]
  simp_rw [total_incidence,← mul_sum]
  dsimp only [C]
  ring

/-- The path Held–Karp inequalities have no explicit upper bounds on the edges. -/
def HeldKarp (e : Edge V) (x : Edge V → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧
  (∀ i, ∑ a ∈ incidentEdges i, x a = rhs e (incidentEdges i)) ∧
  (∀ f : V → Bool, (∃ a b, f a ≠ f b) →
    rhs e (cutEdges f) ≤ ∑ a ∈ cutEdges f, x a)

/-- The tests with no literals give the path Held–Karp constraints. -/
theorem SA.heldKarp {t : ℕ} {e : Edge V} {y : Finset (Edge V) → ℝ}
    (hy : SA e t y) : HeldKarp e (fun a => y {a}) := by
  refine ⟨hy.box_nonneg ∅ [] (by simp) (by simp) (by simp), ?_, ?_⟩
  · intro i
    simpa only [eval, hy.normalized, mul_one] using hy.degree ∅ [] (by simp) (by simp) (by simp) i
  · intro f hf
    simpa only [eval, hy.normalized, mul_one] using
      hy.subtour ∅ [] (by simp) (by simp) (by simp) f hf

/-- Removal of a fixed edge reduces the objective by the cost of that edge. -/
theorem drop_value (e : Edge V) (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    {y : Finset (Edge V) → ℝ} (hf : y {e} = 1) :
    objective c (projection (drop e y)) = objective c (projection y) - c e.1.1 e.1.2 := by
  let C (a : Edge V) := c a.1.1 a.1.2
  have he (i : V) :
      (∑ a ∈ incidentEdges i, c a.1.1 a.1.2 * drop e y {a}) =
      (∑ a ∈ incidentEdges i, c a.1.1 a.1.2 * y {a}) -
        (if e ∈ incidentEdges i then C e else 0) := by
    have ha (a : Edge V) : c a.1.1 a.1.2 * drop e y {a} =
        c a.1.1 a.1.2 * y {a} - (if e = a then C e else 0) := by
      by_cases h : e = a
      · subst a
        simp [drop,hf,C]
      simp [drop,h]
    simp_rw [ha,sum_sub_distrib]
    simp
  unfold objective
  simp_rw [incident_cost c hs,he]
  rw [sum_sub_distrib,total_incidence]
  dsimp [C]
  ring

/-- The lower bound follows from the degree constraints. -/
theorem lower {t : ℕ} {e : Edge V} {y : Finset (Edge V) → ℝ}
    (hy : SA e t y) (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (hc : ∀ i j, i ≠ j → 1 ≤ c i j) :
    (Fintype.card V : ℝ) - 1 ≤ objective c (projection y) := by
  have hbox (a : Edge V) : 0 ≤ y {a} :=
    hy.box_nonneg ∅ [] (by simp) (by simp) (by simp) a
  have hrow (i : V) : 2 - (if e ∈ incidentEdges i then (1:ℝ) else 0) ≤
      ∑ j, c i j * projection y i j := by
    rw [incident_cost c hs]
    have hdeg := hy.degree ∅ [] (by simp) (by simp) (by simp) i
    simp only [eval,hy.normalized,mul_one] at hdeg
    have hv : (2:ℝ) - (if e ∈ incidentEdges i then 1 else 0) = rhs e (incidentEdges i) := by
      unfold rhs
      split <;> norm_num
    rw [hv,← hdeg]
    exact sum_le_sum fun a _ => le_mul_of_one_le_left (hbox a) (hc _ _ a.2.ne)
  have ht := sum_le_sum (s := univ) fun i _ => hrow i
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,total_incidence] at ht
  unfold objective
  linarith

#print axioms unordered_objective
#print axioms SA.heldKarp
#print axioms drop_value
#print axioms lower

end PathSystems
