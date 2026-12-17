import CutObjectives

namespace FractionalCuts

open Finset CutObjectives

/-- Two times the fiber objective is equal to the sum of the cut weights of all fibers. -/
theorem fiber_price {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hs : ∀ u v, x u v = x v u) (f : V → J) :
    2 * objective (fun u v => if f u = f v then 0 else 1) x =
      ∑ j, cutWeight x (univ.filter fun v => f v = j) := by
  have hfun : (fun u v => (2 : ℝ) * (if f u = f v then (0 : ℝ) else 1)) =
      fun u v => ∑ j ∈ (univ : Finset J), delta (univ.filter fun w => f w = j) u v := by
    funext u v
    rw [CutObjectives.fiber_delta_sum f u v]
    split_ifs <;> norm_num
  rw [← objective_mul, hfun, objective_sum]
  exact sum_congr rfl fun j _ => objective_delta hs _

/-- If each cut weight is an even integer, the fiber objective is an integer.
That integer is not less than the number of fibers. -/
theorem fiber_value {J V : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (hx : SubtourFeasible x) (he : ∀ S : Finset V, ∃ k : ℕ, cutWeight x S = 2 * (k : ℝ))
    {f : V → J} (hf : Function.Surjective f) :
    ∃ e : ℕ, Fintype.card J ≤ e ∧
      objective (fun u v => if f u = f v then 0 else 1) x = (e : ℝ) := by
  let F : J → Finset V := fun j => univ.filter fun v => f v = j
  let k : J → ℕ := fun j => Classical.choose (he (F j))
  have hk : ∀ j : J, cutWeight x (F j) = 2 * (k j : ℝ) :=
    fun j => Classical.choose_spec (he (F j))
  have hk1 : ∀ j : J, 1 ≤ k j := by
    intro j
    obtain ⟨v, hv⟩ := hf j
    have hne : (F j).Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
    obtain ⟨j', hj'⟩ := exists_ne j
    obtain ⟨w, hw⟩ := hf j'
    have hprop : F j ≠ univ := by
      intro huniv
      have hmem : w ∈ F j := by
        rw [huniv]
        exact mem_univ w
      exact hj' (hw.symm.trans (mem_filter.mp hmem).2)
    have hcut : 2 ≤ cutWeight x (F j) := hx.subtour (F j) hne hprop
    have hkr : (1 : ℝ) ≤ (k j : ℝ) := by
      linarith [hk j]
    exact_mod_cast hkr
  refine ⟨∑ j : J, k j, ?_, ?_⟩
  · calc
      Fintype.card J = ∑ _j : J, (1 : ℕ) := by simp
      _ ≤ ∑ j : J, k j := sum_le_sum fun j _ => hk1 j
  · have h2 : 2 * objective (fun u v => if f u = f v then 0 else 1) x =
        2 * ((∑ j : J, k j : ℕ) : ℝ) := by
      rw [fiber_price hx.symm f]
      simp_rw [show ∀ j : J, cutWeight x (univ.filter fun v => f v = j) = 2 * (k j : ℝ) from hk]
      rw [← mul_sum]
      push_cast
      rfl
    linarith

#print axioms fiber_price
#print axioms fiber_value

end FractionalCuts
