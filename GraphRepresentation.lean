import RegularGraphPoint

/-!
# A regular multigraph for a rational subtour point

Order each pair of cities. Keep the full multiplicity for the first
order and zero for the other order.
-/

namespace RailBridge

open Finset FractionalCuts

noncomputable section

/-- The degree equations and the scale give a regular multigraph before any cut test. -/
theorem regular_representation {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hs : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0)
    (hr : ∀ i, ∑ j, x i j = 2)
    (k : ℕ) (hk : 0 < k)
    (hscale : ∀ i j, ∃ m : ℕ, (k : ℝ) * x i j = 2 * (m : ℝ)) :
    ∃ (E : Type) (_ : Fintype E) (g : E → V × V),
      (∀ e, (g e).1 ≠ (g e).2) ∧
      (∀ q : V → ℕ,
        (∑ e, (q (g e).1 + q (g e).2)) = k * ∑ v, q v) ∧
      x = graphPoint k g := by
  choose m hm using hscale
  have hsym (i j : V) : m i j = m j i := by
    apply Nat.cast_injective (R := ℝ)
    linarith [hm i j, hm j i, congrArg ((k : ℝ) * ·) (hs i j)]
  have hdiag (i : V) : m i i = 0 := by
    have hi := hm i i
    simpa [hz, eq_comm] using hi
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hrow (i : V) : ∑ j, m i j = k := by
    have he := congrArg (fun f : V → ℝ => ∑ j, f j) (funext (hm i))
    simp only [← mul_sum, hr, ← Nat.cast_sum] at he
    exact Nat.cast_injective (R := ℝ) (by linarith)
  let r := Fintype.equivFin V
  let a := fun i j => if r i < r j then m i j else 0
  have ha (i j : V) : a i j + a j i = m i j := by
    rcases lt_trichotomy (r i) (r j) with ht|he|ht
    · simp [a, ht, not_lt.mpr ht.le]
    · obtain rfl := r.injective he
      simp [a, hdiag]
    · simp [a, ht, not_lt.mpr ht.le, hsym j i]
  let E := Σ i : V, Σ j : V, Fin (a i j)
  let g := fun e : E => (e.1, e.2.1)
  have heq : x = graphPoint k g := by
    funext i j
    have hedges : ∑ e, edgeInd (g e).1 (g e).2 i j = (m i j : ℝ) := by
      rw [← ha i j]
      simp only [E, g, Fintype.sum_sigma]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [edgeInd, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, Nat.cast_add]
      have haux (u v : V) :
          (∑ p, ∑ q, if u = p ∧ v = q then (a p q : ℝ) else 0) = a u v := by
        simp [ite_and]
      rw [haux]
      congr 1
      simpa only [and_comm] using haux j i
    unfold graphPoint
    rw [hedges, div_mul_eq_mul_div, eq_div_iff hk'.ne', mul_comm]
    exact hm i j
  refine ⟨E, inferInstance, g, ?_, ?_, heq⟩
  · rintro ⟨i,j,t⟩ (h : i = j)
    subst j
    have he : a i i = 0 := by simp [a]
    rw [he] at t
    exact Fin.elim0 t
  · intro q
    simp only [E, g, Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    simp only [mul_add, sum_add_distrib]
    rw [sum_comm (f := fun i j => a i j * q j), ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    simp_rw [← add_mul, ha, ← sum_mul, hrow]

#print axioms regular_representation

theorem graph_representation {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (k : ℕ) (hk : 0 < k)
    (hscale : ∀ i j, ∃ m : ℕ, (k : ℝ) * x i j = 2 * (m : ℝ)) :
    ∃ (E : Type) (_ : Fintype E) (g : E → V × V),
      (∀ e, (g e).1 ≠ (g e).2) ∧
      (∀ q : V → ℕ,
        (∑ e, (q (g e).1 + q (g e).2)) = k * ∑ v, q v) ∧
      (∀ f : V → Bool, PathSubtour.Nonconstant f → k ≤ boundary g f) ∧
      x = graphPoint k g := by
  obtain ⟨E, hE, g, hl, hd, heq⟩ :=
    regular_representation hx.symm hx.diag_zero hx.row_sum k hk hscale
  refine ⟨E, hE, g, hl, hd, ?_, heq⟩
  intro f hf
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let S := univ.filter fun i => f i = true
  obtain ⟨u,v,huv⟩ := hf
  have hS (i : V) : decide (i ∈ S) = f i := by simp [S]
  have hn : S.Nonempty := by
    by_cases hu : f u = true
    · exact ⟨u, by simp [S, hu]⟩
    · exact ⟨v, by cases h : f v <;> simp_all [S]⟩
  have hp : S ≠ univ := by
    intro he
    simp [he] at hS
    exact huv ((hS u).trans (hS v).symm)
  have ht := hx.subtour S hn hp
  rw [heq, graphPoint_cut, funext hS, div_mul_eq_mul_div, le_div_iff₀ hk'] at ht
  exact_mod_cast (show (k : ℝ) ≤ boundary g f by linarith)

#print axioms graph_representation

end
end RailBridge
