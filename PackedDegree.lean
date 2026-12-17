import GroupedKey
import GroupBalance
import CyclicPositions
import StepScope
import XorCharacters
import PositionIndicator
import PositionBlocks

/-!
A constant bounds the Boolean character degree of each position indicator.
-/

namespace DoubleOrder

open Finset XorTour XorExpansion

noncomputable section

variable {n : ℕ}

/-- Five input bits determine one packed key. -/
theorem packed_scope (P : Ports n) (b : Eqn n → Bool) (u : Point n) :
    ∃ S : Finset (Var n), S.card ≤ 5 ∧
      ∀ x y : Var n → Bool, (∀ v ∈ S, x v = y v) →
        packed P b x u = packed P b y u := by
  obtain ⟨S,hS,hscope⟩ := step_scope P (flip u.1 b) u.2
  refine ⟨S,hS,fun x y hxy ↦ ?_⟩
  have hflip : ∀ v ∈ S, flip u.1 x v = flip u.1 y v := by
    intro v hv
    simp only [flip,hxy v hv]
  have hkey := (hscope (flip u.1 x) (flip u.1 y) hflip).1
  have hblock : block P b x u = block P b y u := by
    apply blockNo_injective
    rw [← key_block P b x u,← key_block P b y u,hkey]
  simp only [packed,groupAt,hblock,hkey]

/-- A packed cyclic position indicator has degree at most `5365`. -/
theorem position_degree (P : Ports n) (b : Eqn n → Bool)
    (u : Point n) (i : ℕ) :
    (fun x ↦ if OrderedCycle.beforeCount (packed P b x) u = i then (1 : ℝ) else 0) ∈
      XorCharacters.degreeSpace 5365 := by
  classical
  let earlier : (Var n → Bool) → ℕ := fun x ↦
    (univ.filter fun v : Point n => packed P b x v / 536 < packed P b x u / 536).card
  let within : (Var n → Bool) → ℕ := fun x ↦
    OrderedCycle.withinBlock (packed P b x) 536 u
  obtain ⟨Su,hSu,hScopeU⟩ := packed_scope P b u
  have hearlierDepends : XorCharacters.DependsOn Su (fun x ↦ (earlier x : ℝ)) := by
    intro x y hxy
    have hu := hScopeU x y hxy
    have hgroup : groupAt P b x u = groupAt P b y u := by
      apply number_injective
      rw [← packed_bound P b x u,← packed_bound P b y u,hu]
    change ((univ.filter fun v : Point n =>
      packed P b x v / 536 < packed P b x u / 536).card : ℝ) =
      ((univ.filter fun v : Point n =>
        packed P b y v / 536 < packed P b y u / 536).card : ℝ)
    simp_rw [packed_bound]
    rw [hgroup]
    exact_mod_cast group_balance P b x y
      (fun g ↦ number g < number (groupAt P b y u))
  have hwithinDegree : (fun x ↦ (within x : ℝ)) ∈
      XorCharacters.degreeSpace 10 := by
    have heq : (fun x ↦ (within x : ℝ)) =
        ∑ v : Point n, fun x ↦
          if packed P b x v / 536 = packed P b x u / 536 ∧
              packed P b x v < packed P b x u then (1 : ℝ) else 0 := by
      funext x
      simp only [within,OrderedCycle.withinBlock,Finset.card_filter,
        Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        Finset.sum_apply]
    rw [heq]
    apply Submodule.sum_mem
    intro v _
    obtain ⟨Sv,hSv,hScopeV⟩ := packed_scope P b v
    apply XorCharacters.degreeSpace_mono
      ((card_union_le Su Sv).trans (Nat.add_le_add hSu hSv))
    apply XorCharacters.degree_of_dependsOn
    intro x y hxy
    have hu := hScopeU x y fun z hz ↦ hxy z (mem_union_left Sv hz)
    have hv := hScopeV x y fun z hz ↦ hxy z (mem_union_right Su hz)
    simp [hu,hv]
  have hwithinLt (x : Var n → Bool) : within x < 536 := by
    exact OrderedCycle.withinBlock_lt (packed P b x) (packed_inj P b x) 536 (by omega) u
  have hwithinIndicator (j : ℕ) :
      (fun x ↦ if within x = j then (1 : ℝ) else 0) ∈
        XorCharacters.degreeSpace 5360 := by
    simpa [XorCharacters.degreeSystem] using
      (PathSplitSquares.count_indicator XorCharacters.degreeSystem within 10 536 j
        hwithinDegree hwithinLt)
  have hearlierIndicator (j : ℕ) :
      (fun x ↦ if earlier x + j = i then (1 : ℝ) else 0) ∈
        XorCharacters.degreeSpace 5 := by
    apply XorCharacters.degreeSpace_mono hSu
    apply XorCharacters.degree_of_dependsOn
    intro x y hxy
    have hreal := hearlierDepends x y hxy
    change (earlier x : ℝ) = (earlier y : ℝ) at hreal
    have hnat : earlier x = earlier y := by exact_mod_cast hreal
    simp [hnat]
  have hdecomp :
      (fun x ↦ if OrderedCycle.beforeCount (packed P b x) u = i then (1 : ℝ) else 0) =
        ∑ j ∈ range 536, (fun x ↦ if within x = j then (1 : ℝ) else 0) *
          (fun x ↦ if earlier x + j = i then (1 : ℝ) else 0) := by
    funext x
    rw [OrderedCycle.count_split]
    change (if earlier x + within x = i then (1 : ℝ) else 0) = _
    simp only [Finset.sum_apply,Pi.mul_apply]
    rw [sum_eq_single (within x)]
    · simp
    · intro j hj hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot (mem_range.mpr (hwithinLt x))).elim
  rw [hdecomp]
  apply Submodule.sum_mem
  intro j hj
  have hmul := XorCharacters.degreeSpace_mul (hwithinIndicator j) (hearlierIndicator j)
  exact XorCharacters.degreeSpace_mono (by omega) hmul

#print axioms packed_scope
#print axioms position_degree

end

end DoubleOrder
