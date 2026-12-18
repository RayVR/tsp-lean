import SupportObstruction
import TreeSeparator
import RobustTripleCuts

/-!
# Fractional Hamiltonian cycles from separators

Use only edges with cost zero.
If the edge set of cost zero has no fractional Hamiltonian cycle,
a deficient split cover gives a small vertex separator.
For an average of triples, each such separator has a minimum cost of one.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A zero objective excludes each edge with positive cost. -/
theorem zero_price_support {x : V → V → ℝ} (hx : SubtourFeasible x) (f : V → V → ℕ)
    (heq : objective (fun i j => (f i j : ℝ)) x = 0) (a b : V) (hab : 0 < f a b) :
    x a b = 0 := by
  have hnneg (i j : V) : 0 ≤ (f i j : ℝ) * x i j :=
    mul_nonneg (Nat.cast_nonneg _) (hx.nonneg _ _)
  have hsum : ∑ i, ∑ j, (f i j : ℝ) * x i j = 0 := by
    unfold objective at heq
    linarith
  have hrow := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
    (fun j _ => hnneg i j))).mp hsum a (mem_univ _)
  have hedge := (sum_eq_zero_iff_of_nonneg
    (fun j _ => hnneg a j)).mp hrow b (mem_univ _)
  exact (mul_eq_zero.mp hedge).resolve_left (by exact_mod_cast hab.ne')

/-- A condition on disjoint groups gives a fractional Hamiltonian cycle. -/
theorem separator_cycle (hn : 3 ≤ Fintype.card V) (f : V → V → ℕ)
    (hs : ∀ a b, f a b = f b a)
    (hsep : ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset V,
      (∀ j, (A j).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ d ∈ A j, 0 < f a d) →
      2 * (Fintype.card J - 1) ≤ Fintype.card V - ∑ j, (A j).card) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      objective (fun a b => (f a b : ℝ)) x = 0 ∧ ∀ a b, 0 < f a b → x a b = 0 := by
  have hfeas : ∃ x : V → V → ℝ, SubtourFeasible x ∧
      objective (fun a b => (f a b : ℝ)) x ≤ 0 := by
    by_contra! hp
    obtain ⟨M, b, hm, hdef, hf⟩ := support_obstruction hn f hs hp
    obtain ⟨J, fj, hJ, A, hne, hd, hcost, hlt⟩ := tree_separator 2 (by decide) (by decide) M b hm (by omega)
    refine not_le_of_gt hlt (hsep J hJ A hne hd ?_)
    intro i j hij a ha d hd'
    exact Nat.pos_of_ne_zero fun hzero => not_le_of_gt (hcost i j hij a ha d hd') (hf a d hzero)
  obtain ⟨x, hx, hz⟩ := hfeas
  have heq := hz.antisymm (objective_nonneg_of_entries hx fun _ _ => Nat.cast_nonneg _)
  exact ⟨x, hx, heq, zero_price_support hx f heq⟩

/-- An integer price below one on the triple projection vanishes on some subtour point. -/
theorem below_one {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) (f : V → V → ℕ) (hs : ∀ a b, f a b = f b a)
    (hlt : objective (fun a b => (f a b : ℝ)) (used U) < 1) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      objective (fun a b => (f a b : ℝ)) x = 0 ∧ ∀ a b, 0 < f a b → x a b = 0 := by
  classical
  apply separator_cycle hn f hs
  intro J fj hJ A hne hd hcost
  refine hu.robust_support_bound_lt_one hJ _ (fun _ _ => Nat.cast_nonneg _)
    (fun a b => by rw [hs]) A hne hd ?_ hlt
  intro i j hij a ha d hd'
  exact_mod_cast Nat.succ_le_of_lt (hcost i j hij a ha d hd')

#print axioms separator_cycle
#print axioms below_one
end
end HalfCuts
