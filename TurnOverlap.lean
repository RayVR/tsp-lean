import TurnSides

/-!
# Overlap of internal and outward turns
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A positive defect forces one center to support an internal turn and an
outward turn. -/
theorem exists_overlap {x : V → V → ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x) (h : Paired x T) (S : Finset V)
    (hS : S ∈ sides V) (hp : 0 < defect T S) :
    ∃ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∉ S, ∃ d ∉ S,
      0 < T v a b ∧ 0 < T v c d := by
  classical
  let inside (v : V) := ∑ a ∈ S, ∑ b ∈ S, T v a b
  let outside (v : V) := ∑ a ∈ Sᶜ, ∑ b ∈ Sᶜ, T v a b
  let r (v : V) := ∑ a ∈ Sᶜ, x v a
  let P := S.filter fun v => 0 < outside v
  have hside := (mem_filter.mp hS).2
  have hSne : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) hside.1)
  have hcut : 2 ≤ cutWeight x S := hx.subtour S hSne hside.2
  by_contra hoverlap
  push_neg at hoverlap
  have hout_nonneg (v : V) : 0 ≤ outside v := by
    dsimp [outside]
    exact sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ h.1.nonneg v a b
  have hr_nonneg (v : V) : 0 ≤ r v := by
    dsimp [r]
    exact sum_nonneg fun a _ ↦ hx.nonneg v a
  have hin_zero {v : V} (hvS : v ∈ S) (hvP : v ∈ P) : inside v = 0 := by
    have hout : 0 < outside v := (mem_filter.mp hvP).2
    have hexternal : ∃ c ∈ Sᶜ, ∃ d ∈ Sᶜ, 0 < T v c d := by
      by_contra he
      push_neg at he
      have hz : outside v = 0 := by
        dsimp [outside]
        apply sum_eq_zero
        intro c hc
        apply sum_eq_zero
        intro d hd
        exact le_antisymm (he c hc d hd) (h.1.nonneg v c d)
      linarith
    obtain ⟨c, hc, d, hd, hcd⟩ := hexternal
    dsimp [inside]
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    apply le_antisymm
    · apply le_of_not_gt
      intro hab
      exact (not_lt_of_ge
        (hoverlap v hvS a ha b hb c (mem_compl.mp hc) d (mem_compl.mp hd) hab)) hcd
    · exact h.1.nonneg v a b
  have hout_eq {v : V} (hvS : v ∈ S) (hvP : v ∈ P) :
      outside v = 2 * (r v - 1) := by
    have hlocal := local_one_loss hx h S v
    change outside v = inside v + 2 * (r v - 1) at hlocal
    rw [hin_zero hvS hvP] at hlocal
    exact hlocal.trans (zero_add _)
  have hone : oneLoss T S = ∑ v ∈ P, outside v := by
    unfold oneLoss
    change (∑ v ∈ S, outside v) = _
    symm
    apply sum_subset (filter_subset _ _)
    intro v hvS hvP
    have hnpos : ¬ 0 < outside v := fun hpv => hvP (mem_filter.mpr ⟨hvS, hpv⟩)
    exact le_antisymm (le_of_not_gt hnpos) (hout_nonneg v)
  have hsumr : (∑ v ∈ P, r v) ≤ cutWeight x S := by
    have hle : (∑ v ∈ P, r v) ≤ ∑ v ∈ S, r v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun v _ _ ↦ hr_nonneg v)
    simpa [r, cutWeight, crossWeight] using hle
  have hone_bound : oneLoss T S ≤ 2 * (cutWeight x S - 2) := by
    rcases Nat.lt_trichotomy P.card 1 with hP0 | hP1 | hP2
    · have hPe : P = ∅ := card_eq_zero.mp (by omega)
      rw [hone, hPe]
      simp
      linarith
    · obtain ⟨v, hPv⟩ := card_eq_one.mp hP1
      have hvP : v ∈ P := hPv.symm ▸ mem_singleton_self v
      have hvS : v ∈ S := filter_subset _ _ hvP
      have hEraseNe : (S.erase v).Nonempty := by
        rw [← card_pos, card_erase_of_mem hvS]
        omega
      have hEraseProper : S.erase v ≠ univ := by
        intro he
        apply hside.2
        apply eq_univ_of_forall
        intro u
        exact mem_of_mem_erase (he.symm ▸ mem_univ u)
      have hEraseCut := hx.subtour (S.erase v) hEraseNe hEraseProper
      have hid := posimodularity hx.symm S {v}
      have hrv : crossWeight x {v} Sᶜ = r v := by simp [crossWeight, r]
      have hcutv : cutWeight x {v} = 2 := hx.degree_two v
      have herase : cutWeight x (S \ {v}) = cutWeight x (S.erase v) := by
        congr
        ext u
        simp [and_comm]
      have hdiff : cutWeight x ({v} \ S) = 0 := by
        have he : {v} \ S = ∅ := sdiff_eq_empty_iff_subset.mpr
          (singleton_subset_iff.mpr hvS)
        rw [he]
        simp [cutWeight, crossWeight]
      have hinter : S ∩ {v} = {v} := by ext u; simp [hvS]
      have hunion : S ∪ {v} = S := union_eq_left.mpr (singleton_subset_iff.mpr hvS)
      rw [hcutv, herase, hdiff, hinter, hunion, hrv] at hid
      have hrle : 2 * r v ≤ cutWeight x S := by linarith
      rw [hone, hPv]
      simp only [sum_singleton, hout_eq hvS hvP]
      linarith
    · have hcard : (2 : ℝ) ≤ P.card := by exact_mod_cast hP2
      rw [hone]
      calc
        (∑ v ∈ P, outside v) = ∑ v ∈ P, 2 * (r v - 1) := by
          apply sum_congr rfl
          intro v hvP
          exact hout_eq (filter_subset _ _ hvP) hvP
        _ = 2 * ((∑ v ∈ P, r v) - P.card) := by
          simp only [mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          ring
        _ ≤ 2 * (cutWeight x S - 2) := by linarith
  have hid := one_loss_eq hx h S
  linarith

#print axioms exists_overlap

end

end FractionalCuts
