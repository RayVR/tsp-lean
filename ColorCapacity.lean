import TurnWeights

/-!
# Cut capacity of an independent set

An independent set has zero weight on all edges between its vertices.
The cut weight of an independent set is equal to two times its size.
Its complement contains a minimum of two vertices if the graph has a minimum of four vertices.
-/

namespace FractionalCuts
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma cutWeight_le_two_card {x : V → V → ℝ} (hx : SubtourFeasible x) (S : Finset V) :
    cutWeight x S ≤ 2 * (S.card : ℝ) := by
  unfold cutWeight crossWeight
  calc
    ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v ≤ ∑ u ∈ S, ∑ v, x u v :=
      sum_le_sum fun u _ => sum_le_univ_sum_of_nonneg (hx.nonneg u)
    _ = ∑ u ∈ S, (2 : ℝ) := sum_congr rfl fun u _ => hx.row_sum u
    _ = 2 * (S.card : ℝ) := by simp [mul_comm]

/-- The cut weight of an independent set is equal to two times its size. -/
theorem independent_cut {x : V → V → ℝ} (hx : SubtourFeasible x)
    (C : Finset V) (hc : ∀ u ∈ C, ∀ v ∈ C, x u v = 0) :
    cutWeight x C = 2 * (C.card : ℝ) := by
  unfold cutWeight crossWeight
  have hrow : ∀ u ∈ C, ∑ v ∈ Cᶜ, x u v = 2 := by
    intro u hu
    have hsum := sum_add_sum_compl C (fun v => x u v)
    have hzero : ∑ v ∈ C, x u v = 0 := sum_eq_zero fun v hv => hc u hu v hv
    rw [hzero, zero_add, hx.row_sum u] at hsum
    exact hsum
  calc
    ∑ u ∈ C, ∑ v ∈ Cᶜ, x u v = ∑ u ∈ C, (2 : ℝ) := sum_congr rfl hrow
    _ = 2 * (C.card : ℝ) := by simp [mul_comm]

/-- The complement of an independent set has a minimum of two vertices
if the graph has a minimum of four vertices. -/
theorem retained_card {x : V → V → ℝ} (hx : SubtourFeasible x)
    (C : Finset V) (hc : ∀ u ∈ C, ∀ v ∈ C, x u v = 0)
    (hV : 4 ≤ Fintype.card V) :
    2 ≤ Cᶜ.card := by
  have hcut : cutWeight x C = 2 * (C.card : ℝ) := independent_cut hx C hc
  have hle : cutWeight x Cᶜ ≤ 2 * (Cᶜ.card : ℝ) := cutWeight_le_two_card hx Cᶜ
  rw [cutWeight_compl hx.symm C, hcut] at hle
  have hcard_real : (C.card : ℝ) ≤ (Cᶜ.card : ℝ) := by linarith
  have hcard : C.card ≤ Cᶜ.card := Nat.cast_le.mp hcard_real
  have htotal : C.card + Cᶜ.card = Fintype.card V := card_add_card_compl C
  omega

/-- An independent set cannot contain a large side of a cut of weight less than four. -/
theorem protect_small {x : V → V → ℝ} (hx : SubtourFeasible x)
    (C : Finset V) (hc : ∀ u ∈ C, ∀ v ∈ C, x u v = 0)
    (S : Finset V) (ha : 2 ≤ S.card) (hb : 2 ≤ Sᶜ.card) (hs : cutWeight x S < 4) :
    ProtectedCut Cᶜ S := by
  have hside : ∀ A : Finset V, 2 ≤ A.card → cutWeight x A < 4 → (A ∩ Cᶜ).Nonempty := by
    intro A hA hcut
    by_contra hne
    have hsub : A ⊆ C := by
      intro u hu
      by_contra huC
      exact hne ⟨u, mem_inter.mpr ⟨hu, mem_compl.mpr huC⟩⟩
    have hA_ind : ∀ u ∈ A, ∀ v ∈ A, x u v = 0 :=
      fun u hu v hv => hc u (hsub hu) v (hsub hv)
    have heq : cutWeight x A = 2 * (A.card : ℝ) := independent_cut hx A hA_ind
    have hcard : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    linarith
  refine ⟨hside S ha hs, hside Sᶜ hb ?_⟩
  rw [cutWeight_compl hx.symm S]
  exact hs

#print axioms independent_cut
#print axioms retained_card
#print axioms protect_small

end FractionalCuts
