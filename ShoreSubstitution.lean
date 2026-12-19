import ShoreJoin

/-!
# A common four-thirds bound through a substitution

Internal costs add across the children and the edges between them.
The choice for each child depends only on its pattern.
-/
namespace CutParityLaw

open Finset

noncomputable section

open RailBridge

variable {I B : Type} [Fintype I] [Fintype B]
    {V E : I → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {r : Ω → Pattern}
    {t : Ω → I → Pattern} {m : Ω → B → ℕ} {k : Fin 3}

theorem Rule.expected_cost (h : Rule u e k μ r t m)
    (f : I → Pattern → ℝ) (C : I → ℝ) (Bcost : B → ℝ)
    (hf : ∀ i k', mean (corner k') (f i) ≤ C i)
    (hb : ∀ b, 0 ≤ Bcost b) :
    (∑ x, μ x * ((∑ i, f i (t x i)) + price Bcost (m x))) ≤
      (∑ i, C i) + 2 / 3 * ∑ b, Bcost b := by
  simp only [mul_add,sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    obtain ⟨w,hp,hw⟩ := h.outputs i
    rw [← hp.mean_eq]
    exact mean_le hw (hf i)
  simp only [price,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  calc
    _ = (∑ x, μ x * (m x b : ℝ)) * Bcost b := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.bound b) (hb b)

/-- Replace each child of a connector with a shore. -/
theorem Connector.substitute (h : Connector u e) (hs : ∀ i, Shore (g i) (a i)) :
    Shore (join g a e) (locate a ∘ u) := by
  classical
  intro c hc
  let d (i : I) (j : E i) := c (.inl ⟨i,j⟩)
  let l (b : B) := c (.inr b)
  choose y hy hcost using fun i => hs i (d i) (fun j => hc _)
  apply select_by_parent (Fills (join g a e) (locate a ∘ u)) (price c)
  intro k
  obtain ⟨Ω,_,μ,r,t,m,hr⟩ := h k
  refine ⟨Ω,_,μ,r,fun x => copies (fun i => y i (t x i)) (m x),hr.nonneg,hr.root,
    fun x => hr.fills x (fun i => hy i (t x i)),?_⟩
  have hprice (x) : price c (copies (fun i => y i (t x i)) (m x)) =
      (∑ i, price (d i) (y i (t x i))) + price l (m x) := by
    rw [price,Fintype.sum_sum_type,Fintype.sum_sigma]
    rfl
  simp_rw [hprice]
  rw [Fintype.sum_sum_type c,Fintype.sum_sigma, mul_add,mul_sum]
  exact hr.expected_cost (fun i p => price (d i) (y i p))
    (fun i => 2/3 * ∑ j, d i j) l hcost (fun b => hc _)

#print axioms Rule.expected_cost
#print axioms Connector.substitute

end
end CutParityLaw
