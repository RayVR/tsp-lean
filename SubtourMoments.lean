import LiftedSubtour
import CutObjectives

namespace LiftedSubtour
open Finset FractionalCuts LiteralLifting
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each positive or negative literal costs one unit of the level.
The test applies to each degree, box and subtour constraint. -/
structure Signed (d : ℕ) (m : Finset (V × V) → ℝ) : Prop where
  normalized : m ∅ = 1
  tests : ∀ S N, S.card + N.length ≤ d →
    feasible (eval m S N) (fun u v => eval m (insert (u,v) S) N)

variable {d : ℕ} {m : Finset (V × V) → ℝ}

theorem Signed.mono (h : Signed d m) {k : ℕ} (hk : k ≤ d) : Signed k m :=
  ⟨h.normalized,fun S N hSN => h.tests S N (hSN.trans hk)⟩

theorem Signed.positive (h : Signed d m) (S : Finset (V × V)) (hS : S.card ≤ d) :
    feasible (m S) (fun u v => m (insert (u,v) S)) := by
  simpa only [eval] using h.tests S [] (by simpa using hS)

theorem Signed.base (h : Signed d m) :
    feasible 1 (fun u v => m {(u,v)}) := by
  simpa only [h.normalized,insert_empty_eq] using h.positive ∅ (Nat.zero_le _)

theorem Signed.nonneg (h : Signed d m) (S : Finset (V × V)) (hs : S.card ≤ d+1) :
    0 ≤ m S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨⟨u,v⟩,he⟩
  · rw [h.normalized]
    exact zero_le_one
  have hcard := card_erase_add_one he
  simpa only [insert_erase he] using
    (h.positive (S.erase (u,v)) (by omega)).nonneg_x u v

/-- A feasible point satisfies each proper cut bound at its scale. -/
theorem feasible.cut_lower {q : ℝ} {x : V → V → ℝ} (h : feasible q x)
    {C : Finset V} (hne : C.Nonempty) (hproper : C ≠ univ) :
    2 * q ≤ cutWeight x C := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,_,hv⟩ := exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ C,hproper⟩)
  have hsub := h.subtour (fun i => decide (i ∈ C)) ⟨u,v,by simp [hu,hv]⟩
  rw [← CutObjectives.objective_delta h.symm C]
  simpa only [mul_one,objective,CutObjectives.delta,ite_mul,one_mul,zero_mul,sum_filter]
    using hsub

/-- The cut test on Boolean labels gives the Held–Karp cut inequality. -/
theorem feasible.toSubtourFeasible {x : V → V → ℝ} (h : feasible 1 x) : SubtourFeasible x := by
  refine ⟨h.symm,h.diag,h.nonneg_x,?_,?_⟩
  · intro u
    simp only [degree,cutWeight,crossWeight,sum_singleton]
    have he : ({u}ᶜ : Finset V) = univ.erase u := by ext v; simp [eq_comm]
    have hr := h.row_sum u
    rw [← add_sum_erase univ (x u) (mem_univ u),h.diag,zero_add,mul_one] at hr
    exact he.symm ▸ hr
  · intro U hne hU
    simpa only [mul_one] using h.cut_lower hne hU

theorem Signed.projection (h : Signed d m) : SubtourFeasible (fun u v => m {(u,v)}) :=
  h.base.toSubtourFeasible

#print axioms Signed.positive
#print axioms Signed.nonneg
#print axioms feasible.cut_lower
#print axioms Signed.projection
end LiftedSubtour
