import IndependentTurns
import ColorCapacity

/-!
# Shortcuts from four independent sets

The four choices use each edge at its two endpoints. For a cut of weight
less than four, each choice can use no more than the initial cut slack.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- A full pairing with a bound on the loss at each cut with two large sides. -/
structure FullTurns (x : V → V → ℝ) (T : V → V → V → ℝ) : Prop where
  nonneg : ∀ v a b, 0 ≤ T v a b
  symm : ∀ v a b, T v a b = T v b a
  diag : ∀ v a, T v a a = 0
  rows : ∀ v a, used T v a = x v a
  cuts : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → loss T S ≤ 4 * (cutWeight x S - 2)

private theorem loss_sum (F : Fin 4 → V → V → V → ℝ) (S : Finset V) :
    loss (fun v a b => ∑ i, F i v a b) S = ∑ i, loss (F i) S := by
  simp only [loss,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

/-- A support with four colors suffices for all cut bounds. -/
theorem full_turns (hx : SubtourFeasible x) (hn : 4 ≤ Fintype.card V)
    (f : V → Fin 4) (hf : ∀ a b, 0 < x a b → f a ≠ f b) :
    ∃ T, FullTurns x T := by
  let C (i : Fin 4) := univ.filter (fun v => f v = i)
  have hi (i : Fin 4) : ∀ a ∈ C i, ∀ b ∈ C i, x a b = 0 := by
    intro a ha b hb
    exact le_antisymm (le_of_not_gt fun h => hf a b h
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)) (hx.nonneg a b)
  have he (i : Fin 4) := independent_turns hx (C i)ᶜ (retained_card hx _ (hi i) hn)
    (fun a ha b hb => hi i a (by simpa using ha) b (by simpa using hb))
  choose F hF hu using he
  let T (v a b : V) := ∑ i, F i v a b
  have h0 (v a b : V) : 0 ≤ T v a b := sum_nonneg fun i _ => (hF i).nonneg v a b
  have hs (v a b : V) : T v a b = T v b a := sum_congr rfl fun i _ => (hF i).symm v a b
  have hd (v a : V) : T v a a = 0 := sum_eq_zero fun i _ => (hF i).diag v a
  have hrow (v a : V) : used T v a = x v a := by
    have hsum : used T v a = ∑ i, used (F i) v a := sum_comm
    rw [hsum]
    simp [hu,C]
  refine ⟨T,h0,hs,hd,hrow,fun S ha hb => ?_⟩
  by_cases hlt : cutWeight x S < 4
  · have hle (i : Fin 4) : loss (F i) S ≤ cutWeight x S - 2 :=
      (hF i).cuts S (protect_small hx _ (hi i) S ha hb hlt)
    rw [show loss T S = ∑ i, loss (F i) S from loss_sum F S]
    simpa [mul_sub] using (sum_le_sum (s := univ) fun i _ => hle i)
  · have hn' : 0 ≤ cutWeight (joined T) S :=
      sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun v _ => h0 v a b
    rw [loss_identity hs,show used T = x from funext fun v => funext (hrow v),
      objective_delta hx.symm]
    linarith

#print axioms full_turns
end
end FractionalCuts
