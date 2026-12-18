import SwitchParity

/-!
# The six edge sets for two cycles with switches

The six choices use three sets of rails with a second copy.
Each rail belongs to one of these sets.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def Fits (A B : Equiv.Perm I) (p q u v : I → Bool)
    (U P Q : Finset I) : Prop :=
  ∀ f g : I → ZMod 2,
    sideSum A p q P f g + sideSum B u v Q f g =
      ∑ i ∈ U, (f i + g i)

omit [Fintype I] in
private theorem sideSum_union (A : Equiv.Perm I) (p q : I → Bool)
    {P Q : Finset I} (hPQ : Disjoint P Q) (f g : I → ZMod 2) :
    sideSum A p q (P ∪ Q) f g = sideSum A p q P f g + sideSum A p q Q f g := by
  unfold sideSum
  exact Finset.sum_union hPQ

private theorem sideSum_compl (A : Equiv.Perm I) (p q : I → Bool)
    (W P : Finset I) (hW : ∀ i, i ∈ W ↔ p i ≠ q i) (f g : I → ZMod 2) :
    sideSum A p q Pᶜ f g = sideSum A p q P f g + ∑ i ∈ W, (f i + g i) := by
  have hparts := sideSum_union A p q (show Disjoint P Pᶜ from disjoint_compl_right) f g
  rw [Finset.union_compl, sideSum_all A p q W hW f g] at hparts
  calc
    sideSum A p q Pᶜ f g = sideSum A p q Pᶜ f g +
        (sideSum A p q P f g + sideSum A p q P f g) := by
      rw [show sideSum A p q P f g + sideSum A p q P f g = 0 by
        have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        calc
          sideSum A p q P f g + sideSum A p q P f g =
              2 * sideSum A p q P f g := by ring
          _ = 0 := by rw [htwo, zero_mul], add_zero]
    _ = sideSum A p q P f g +
        (sideSum A p q P f g + sideSum A p q Pᶜ f g) := by ac_rfl
    _ = sideSum A p q P f g + ∑ i ∈ W, (f i + g i) := by rw [← hparts]

private theorem restricted_sum_as_ite {Rng : Type} [AddCommMonoid Rng]
    (S : Finset I) (R : I → Rng) :
    (∑ i ∈ S, R i) = ∑ i, if i ∈ S then R i else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem toggle_sum {U W : Finset I} (hWU : Wᶜ ⊆ U)
    (R : I → ZMod 2) :
    (∑ i ∈ U, R i) + (∑ i ∈ W, R i) =
      ∑ i ∈ (W ∩ U)ᶜ, R i := by
  rw [restricted_sum_as_ite U R, restricted_sum_as_ite W R,
    restricted_sum_as_ite ((W ∩ U)ᶜ) R, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hiW : i ∈ W <;> by_cases hiU : i ∈ U
  · simp [hiW, hiU]
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    calc
      R i + R i = 2 * R i := by ring
      _ = 0 := by rw [htwo, zero_mul]
  · simp [hiW, hiU]
  · simp [hiW, hiU]
  · exact (hiU (hWU (by simp [hiW]))).elim

private theorem real_partition {U W : Finset I} (hWU : Wᶜ ⊆ U) (R : I → ℝ) :
    (∑ i ∈ Uᶜ, R i) + (∑ i ∈ (W ∩ U), R i) +
      (∑ i ∈ Wᶜ, R i) = ∑ i, R i := by
  have hU : Uᶜ ⊆ W := by
    intro i hi
    by_contra hiW
    exact (Finset.mem_compl.mp hi) (hWU (by simpa using hiW))
  rw [restricted_sum_as_ite Uᶜ R, restricted_sum_as_ite (W ∩ U) R,
    restricted_sum_as_ite Wᶜ R]
  calc
    ((∑ i, if i ∈ Uᶜ then R i else 0) +
        (∑ i, if i ∈ W ∩ U then R i else 0) +
        (∑ i, if i ∈ Wᶜ then R i else 0)) =
        ∑ i, ((if i ∈ Uᶜ then R i else 0) +
          (if i ∈ W ∩ U then R i else 0) +
          (if i ∈ Wᶜ then R i else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = ∑ i, R i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hiW : i ∈ W <;> by_cases hiU : i ∈ U <;> simp [hiW, hiU]
      exact (hiU (hWU (by simp [hiW]))).elim

theorem switch_options (A B : Equiv.Perm I) (p q u v : I → Bool) (W : Finset I)
    (hsw : ∀ i ∈ W, p i ≠ q i ∧ u i ≠ v i)
    (hstraight : ∀ i ∉ W, p i = q i ∧ u i = v i ∧ p i ≠ u i)
    (hcase : W.Nonempty ∨ Even (Fintype.card I))
    (hcycleA : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (A i) = false)
    (hcycleB : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (B i) = false) :
    ∃ U V P Q : Finset I,
      (P.card ≤ (Fintype.card I + 1) / 2 ∧ Pᶜ.card ≤ (Fintype.card I + 1) / 2) ∧
      (Q.card ≤ (Fintype.card I + 1) / 2 ∧ Qᶜ.card ≤ (Fintype.card I + 1) / 2) ∧
      (∀ R : I → ℝ, (∑ i ∈ Uᶜ, R i) + (∑ i ∈ Vᶜ, R i) +
        (∑ i ∈ Wᶜ, R i) = ∑ i, R i) ∧
      Fits A B p q u v U P Q ∧
      Fits A B p q u v V P Qᶜ ∧
      Fits A B p q u v V Pᶜ Q ∧
      Fits A B p q u v U Pᶜ Qᶜ ∧
      Fits A B p q u v W Finset.univ ∅ ∧
      Fits A B p q u v W ∅ Finset.univ := by
  obtain ⟨T, hTeven, hWT, hmiss⟩ : ∃ T : Finset I,
      Even T.card ∧ Wᶜ ⊆ T ∧ Fintype.card I ≤ T.card + 1 := by
    by_cases heven : Even (Fintype.card I)
    · exact ⟨Finset.univ, by simpa, Finset.subset_univ _, by simp⟩
    · have hWne : W.Nonempty := hcase.resolve_right heven
      obtain ⟨a, haW⟩ := hWne
      refine ⟨Finset.univ.erase a, ?_, ?_, ?_⟩
      · have hodd : Odd (Fintype.card I) := Nat.not_even_iff_odd.mp heven
        have hcard : (Finset.univ.erase a : Finset I).card = Fintype.card I - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        rw [hcard]
        exact Nat.Odd.sub_odd hodd (show Odd (1 : ℕ) by norm_num)
      · intro i hi
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ i⟩
        intro hia
        subst i
        exact (Finset.mem_compl.mp hi) haW
      · rw [card_erase_of_mem (mem_univ a), card_univ]
        omega
  obtain ⟨P, hP⟩ := cap_alternation_compl A hcycleA T hTeven
  obtain ⟨Q, hQ⟩ := cap_alternation_compl B hcycleB T hTeven
  obtain ⟨U, hWU, hfit⟩ := switch_parity A B p q u v W T P Q hsw hstraight hWT
    (fun f => (hP f).1) (fun f => (hQ f).1)
  let V := (W ∩ U)ᶜ
  have hWA : ∀ i, i ∈ W ↔ p i ≠ q i := by
    intro i
    constructor
    · intro hi
      exact (hsw i hi).1
    · intro hi
      by_cases hiW : i ∈ W
      · exact hiW
      · exact (hi (hstraight i hiW).1).elim
  have hWB : ∀ i, i ∈ W ↔ u i ≠ v i := by
    intro i
    constructor
    · intro hi
      exact (hsw i hi).2
    · intro hi
      by_cases hiW : i ∈ W
      · exact hiW
      · exact (hi (hstraight i hiW).2.1).elim
  have hfitPQ : Fits A B p q u v U P Q := hfit
  have hfitPQc : Fits A B p q u v V P Qᶜ := by
    intro f g
    rw [sideSum_compl B u v W Q hWB]
    calc
      sideSum A p q P f g +
          (sideSum B u v Q f g + ∑ i ∈ W, (f i + g i)) =
          (sideSum A p q P f g + sideSum B u v Q f g) +
            ∑ i ∈ W, (f i + g i) := by ac_rfl
      _ = (∑ i ∈ U, (f i + g i)) + ∑ i ∈ W, (f i + g i) := by
        rw [hfitPQ f g]
      _ = ∑ i ∈ V, (f i + g i) := by
        simpa [V] using toggle_sum hWU (fun i => f i + g i)
  have hfitPcQ : Fits A B p q u v V Pᶜ Q := by
    intro f g
    rw [sideSum_compl A p q W P hWA]
    calc
      (sideSum A p q P f g + ∑ i ∈ W, (f i + g i)) +
          sideSum B u v Q f g =
          (sideSum A p q P f g + sideSum B u v Q f g) +
            ∑ i ∈ W, (f i + g i) := by ac_rfl
      _ = (∑ i ∈ U, (f i + g i)) + ∑ i ∈ W, (f i + g i) := by
        rw [hfitPQ f g]
      _ = ∑ i ∈ V, (f i + g i) := by
        simpa [V] using toggle_sum hWU (fun i => f i + g i)
  have hfitPcQc : Fits A B p q u v U Pᶜ Qᶜ := by
    intro f g
    rw [sideSum_compl A p q W P hWA, sideSum_compl B u v W Q hWB]
    have hzero : (∑ i ∈ W, (f i + g i)) + ∑ i ∈ W, (f i + g i) = 0 := by
      have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      calc
        (∑ i ∈ W, (f i + g i)) + ∑ i ∈ W, (f i + g i) =
            2 * ∑ i ∈ W, (f i + g i) := by ring
        _ = 0 := by rw [htwo, zero_mul]
    calc
      (sideSum A p q P f g + ∑ i ∈ W, (f i + g i)) +
          (sideSum B u v Q f g + ∑ i ∈ W, (f i + g i)) =
          (sideSum A p q P f g + sideSum B u v Q f g) +
            ((∑ i ∈ W, (f i + g i)) + ∑ i ∈ W, (f i + g i)) := by ac_rfl
      _ = sideSum A p q P f g + sideSum B u v Q f g := by rw [hzero, add_zero]
      _ = ∑ i ∈ U, (f i + g i) := hfitPQ f g
  have hfitA : Fits A B p q u v W Finset.univ ∅ := by
    intro f g
    rw [sideSum_all A p q W hWA f g]
    simp [sideSum]
  have hfitB : Fits A B p q u v W ∅ Finset.univ := by
    intro f g
    rw [sideSum_all B u v W hWB f g]
    simp [sideSum]
  have hPcard := boundary_nearly_balanced A P T hmiss
    (fun f => (hP f).1) (fun f => (hP f).2)
  have hQcard := boundary_nearly_balanced B Q T hmiss
    (fun f => (hQ f).1) (fun f => (hQ f).2)
  refine ⟨U, V, P, Q, hPcard, hQcard, ?_, hfitPQ, hfitPQc, hfitPcQ, hfitPcQc, hfitA, hfitB⟩
  intro R
  simpa [V] using real_partition hWU R

#print axioms RailBridge.switch_options

end

end RailBridge
