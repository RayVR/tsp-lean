import PackedPlacement
import PackedSuccessor
import DoubleLower
import ParityTours
import PositionArcs

/-!
# The cost of a permutation in the parity construction

The position of each city has low degree. Two positions give each arc.
One local parity equation excludes each arc of cost two.
-/

namespace DoubleOrder
open OrderedCycle XorExpansion XorCharacters XorTour TripleMetric Finset
noncomputable section

variable {n d : ℕ} [NeZero n] {P : Ports n} {b : Eqn n → Bool}

omit [NeZero n] in
theorem city_count (n : ℕ) : Fintype.card (City (Point n)) = 20886*n := by
  simp only [Point,Fintype.card_prod,Fintype.card_bool,node_card,Fintype.card_fin]
  ring

/-- The linear test of the total cost equals the number of cities. -/
theorem placement_price (P : Ports n) (b : Eqn n → Bool)
    (μ : ((Var n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hn : μ 1 = 1)
    (hz : ∀ i (f : (Var n → Bool) → ℝ), f ∈ degreeSpace d →
      (∀ ω, f ω = 0 ∨ f ω = 1) → (∀ ω, parity P ω i = b i → f ω = 0) → μ f = 0)
    (hd : 2*5365 ≤ d) :
    μ (fun ω => ∑ u, ∑ v, cost (allowed P b) u v *
      x (fun _ : Unit => index ∘ placement P b ω) u v ()) =
      (Fintype.card (City (Point n)) : ℝ) := by
  let f := fun (ω : Var n → Bool) (u : City (Point n)) => index (placement P b ω u)
  let c := cost (allowed P b)
  have hV : 2 ≤ Fintype.card (Point n) := by
    simp only [Point,Fintype.card_prod,Fintype.card_bool,node_card]
    have := NeZero.pos n
    omega
  have hcard : 2 ≤ Fintype.card (City (Point n)) := by
    rw [city_count]
    have := NeZero.pos n
    omega
  have hi (ω) : Function.Injective (f ω) := index_injective.comp (placement P b ω).injective
  have hcheap (u v : City (Point n)) : c u v * μ (x f u v) = μ (x f u v) := by
    by_cases he : c u v = 1
    · rw [he,one_mul]
    obtain ⟨i,hi'⟩ := packed_allowed P b u.1
    have hdeg : x f u v ∈ degreeSpace d :=
      degreeSpace_mono hd (arc_mem_space degreeSystem 5365 index (placement P b)
        (placement_degree P b) u v)
    have hzero : μ (x f u v) = 0 := by
      apply hz i _ hdeg
      · intro ω
        unfold x
        split <;> simp
      intro ω hω
      unfold x
      rw [if_neg]
      intro hnext
      exact he (triple_cheap hV _ (packed_inj P b ω) _ _ _
        ((placement_next P b ω u v).mp hnext) (hi' ω hω v.1))
    rw [hzero,mul_zero]
  letI : LinearOrder (City (Point n)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hrow (u) : ∑ v, x f u v = 1 := by
    funext ω
    rw [sum_apply]
    exact x_row_sum hcard f hi u ω
  have heq : (fun ω => ∑ u, ∑ v, cost (allowed P b) u v *
      x (fun _ : Unit => index ∘ placement P b ω) u v ()) =
      ∑ u, ∑ v, c u v • x f u v := by
    funext ω
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [heq,map_sum]
  have hcost (u) : μ (∑ v, c u v • x f u v) = 1 := by
    simp only [map_sum,map_smul,smul_eq_mul,hcheap]
    rw [← map_sum,hrow,hn]
  simp [hcost]

#print axioms placement_price
end
end DoubleOrder
