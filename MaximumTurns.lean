import TurnWeights
import Mathlib.Topology.Order.Compact

/-!
# Maximum partial shortcuts

The set of partial shortcuts is closed in the coordinate box from 0 to 2.
The zero map is in this set.
Thus, the total weight has a maximum.
-/

namespace FractionalCuts
open Finset Set
noncomputable section

private theorem zero_partialTurns {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (R : Finset V) :
    PartialTurns x R (fun _ _ _ => 0) where
  nonneg _ _ _ := le_rfl
  symm _ _ _ := rfl
  diag _ _ := rfl
  cap v a := by
    simp only [used, sum_const_zero]
    split_ifs
    · exact le_rfl
    · exact hx.nonneg v a
  cuts S hS := by
    simp only [loss, mul_zero, sum_const_zero]
    obtain ⟨u, hu⟩ := hS.1
    obtain ⟨w, hw⟩ := hS.2
    have hSne : S.Nonempty := ⟨u, (mem_inter.mp hu).1⟩
    have hSuniv : S ≠ univ := by
      intro h
      have hwS : w ∈ S := h ▸ mem_univ w
      exact (mem_compl.mp (mem_inter.mp hw).1) hwS
    linarith [hx.subtour S hSne hSuniv]

theorem partialTurns_mem_Icc {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (R : Finset V)
    {T : V → V → V → ℝ} (hT : PartialTurns x R T) :
    T ∈ Set.Icc (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 2) := by
  refine ⟨fun v a b => hT.nonneg v a b, fun v a b => ?_⟩
  have hle_used : T v a b ≤ used T v a :=
    single_le_sum (fun c _ => hT.nonneg v a c) (mem_univ b)
  have hcap := hT.cap v a
  have hle_x : (if v ∈ R then (0 : ℝ) else x v a) ≤ x v a := by
    split_ifs
    · exact hx.nonneg v a
    · exact le_rfl
  have hx_le_two : x v a ≤ 2 := by
    calc
      x v a ≤ ∑ w, x v w := single_le_sum (fun w _ => hx.nonneg v w) (mem_univ a)
      _ = 2 := hx.row_sum v
  exact (hle_used.trans hcap).trans (hle_x.trans hx_le_two)

theorem isClosed_partialTurns {V : Type} [Fintype V] [DecidableEq V]
    (x : V → V → ℝ) (R : Finset V) :
    IsClosed {T : V → V → V → ℝ | PartialTurns x R T} := by
  have hcoord (v a b : V) : Continuous (fun T : V → V → V → ℝ => T v a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply v))
  have hused (v a : V) : Continuous (fun T : V → V → V → ℝ => used T v a) :=
    continuous_finset_sum _ fun b _ => hcoord v a b
  have hloss (S : Finset V) : Continuous (fun T : V → V → V → ℝ => loss T S) :=
    continuous_finset_sum _ fun v _ =>
      continuous_finset_sum _ fun a _ =>
        continuous_finset_sum _ fun b _ =>
          continuous_const.mul (hcoord v a b)
  let Snonneg : Set (V → V → V → ℝ) := ⋂ v, ⋂ a, ⋂ b, {T | 0 ≤ T v a b}
  let Ssymm : Set (V → V → V → ℝ) := ⋂ v, ⋂ a, ⋂ b, {T | T v a b = T v b a}
  let Sdiag : Set (V → V → V → ℝ) := ⋂ v, ⋂ a, {T | T v a a = 0}
  let Scap : Set (V → V → V → ℝ) :=
    ⋂ v, ⋂ a, {T | used T v a ≤ if v ∈ R then 0 else x v a}
  let Scuts : Set (V → V → V → ℝ) :=
    ⋂ S, ⋂ _h : ProtectedCut R S, {T | loss T S ≤ cutWeight x S - 2}
  have hEq : {T : V → V → V → ℝ | PartialTurns x R T} =
      Snonneg ∩ (Ssymm ∩ (Sdiag ∩ (Scap ∩ Scuts))) := by
    ext T
    simp only [Snonneg, Ssymm, Sdiag, Scap, Scuts, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨h.nonneg, h.symm, h.diag, h.cap, h.cuts⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
  rw [hEq]
  exact (isClosed_iInter fun v => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le continuous_const (hcoord v a b)).inter
    ((isClosed_iInter fun v => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (hcoord v a b) (hcoord v b a)).inter
    ((isClosed_iInter fun v => isClosed_iInter fun a =>
      isClosed_eq (hcoord v a a) continuous_const).inter
    ((isClosed_iInter fun v => isClosed_iInter fun a =>
      isClosed_le (hused v a) continuous_const).inter
    (isClosed_iInter fun S => isClosed_iInter fun _ =>
      isClosed_le (hloss S) continuous_const))))

/-- A `SubtourFeasible` point has a `PartialTurns` map of maximum total weight. -/
theorem maximum_turns {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) (R : Finset V) :
    ∃ T : V → V → V → ℝ, PartialTurns x R T ∧
      ∀ U, PartialTurns x R U → (∑ v, ∑ a, used U v a) ≤ ∑ v, ∑ a, used T v a := by
  let K : Set (V → V → V → ℝ) := {T | PartialTurns x R T}
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (isClosed_partialTurns x R)
      (fun _ hT => partialTurns_mem_Icc hx R hT)
  have hKnonempty : K.Nonempty := ⟨fun _ _ _ => 0, zero_partialTurns hx R⟩
  have hcont : Continuous (fun T : V → V → V → ℝ => ∑ v, ∑ a, used T v a) :=
    continuous_finset_sum _ fun v _ =>
      continuous_finset_sum _ fun a _ =>
        continuous_finset_sum _ fun b _ =>
          (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply v))
  obtain ⟨T, hT, hmax⟩ := hKcompact.exists_isMaxOn hKnonempty hcont.continuousOn
  exact ⟨T, hT, fun U hU => hmax hU⟩

#print axioms maximum_turns

end
end FractionalCuts
