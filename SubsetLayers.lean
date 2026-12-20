import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Double counts on subsets of fixed size

Count a subset with a specified element in the subset or in its complement.
-/

namespace SubsetLayers
open Finset

variable {I : Type*} [DecidableEq I]

theorem sum_erase_powersetCard_swap (A : Finset I) (r : ℕ) (F : I → Finset I → ℝ) :
    ∑ v ∈ A, ∑ T ∈ (A.erase v).powersetCard r, F v T =
      ∑ T ∈ A.powersetCard r, ∑ v ∈ A \ T, F v T := by
  have h1 : ∀ v ∈ A,
      ∑ T ∈ (A.erase v).powersetCard r, F v T =
        ∑ T ∈ A.powersetCard r, if v ∉ T then F v T else 0 := by
    intro v _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp [Finset.mem_sdiff]

theorem sum_erase_powersetCard (R : Finset I) (r : ℕ) (f : Finset I → ℝ) :
    ∑ u ∈ R, ∑ T ∈ (R.erase u).powersetCard r, f T =
      ((R.card - r : ℕ) : ℝ) * ∑ T ∈ R.powersetCard r, f T := by
  rw [sum_erase_powersetCard_swap R r (fun _ => f), mul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
  rw [sum_const, nsmul_eq_mul, card_sdiff hsub, hc]

theorem sum_insert_powersetCard (R : Finset I) (r : ℕ) (f : Finset I → ℝ) :
    ∑ u ∈ R, ∑ T ∈ (R.erase u).powersetCard r, f (insert u T) =
      ((r + 1 : ℕ) : ℝ) * ∑ U ∈ R.powersetCard (r + 1), f U := by
  have hinner : ∀ u ∈ R,
      ∑ T ∈ (R.erase u).powersetCard r, f (insert u T) =
        ∑ U ∈ R.powersetCard (r + 1), if u ∈ U then f U else 0 := by
    intro u hu
    have hinj : Set.InjOn (insert u) (((R.erase u).powersetCard r : Finset (Finset I)) : Set (Finset I)) := by
      intro A hA B hB hab
      have huA : u ∉ A := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hA).1).2
      have huB : u ∉ B := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hB).1).2
      have h1 := congrArg (fun X => X.erase u) hab
      simpa [Finset.erase_insert huA, Finset.erase_insert huB] using h1
    rw [← Finset.sum_image hinj, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext U
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
      have huT : u ∉ T := (Finset.subset_erase.mp hTsub).2
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.Subset.trans hTsub (Finset.erase_subset u R)⟩, ?_⟩,
        Finset.mem_insert_self u T⟩
      rw [Finset.card_insert_of_not_mem huT, hTcard]
    · rintro ⟨⟨hUsub, hUcard⟩, huU⟩
      refine ⟨U.erase u, ⟨?_, ?_⟩, Finset.insert_erase huU⟩
      · exact Finset.subset_erase.mpr ⟨Finset.Subset.trans (Finset.erase_subset u U) hUsub,
          Finset.not_mem_erase u U⟩
      · rw [Finset.card_erase_of_mem huU, hUcard]
        omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hsub : U ⊆ R := (Finset.mem_powersetCard.mp hU).1
  have hcardU : U.card = r + 1 := (Finset.mem_powersetCard.mp hU).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : R.filter (fun u => u ∈ U) = U := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hu => ⟨hsub hu, hu⟩⟩
  rw [hfilt, hcardU]

end SubsetLayers

/-!
# Expected decrease between consecutive layers

The total decrease for all new elements gives a recurrence for the sums on layers.
-/

namespace SubsetLayers
open Finset
variable {I : Type} [DecidableEq I]

theorem drop_layer (s : Finset I) (d : ℕ) (r : Finset I → ℝ)
    (h : ∀ T ⊆ s, (d : ℝ) * r T ≤ ∑ i ∈ s \ T, (r T - r (insert i T)))
    (j : ℕ) (hj : j ≤ s.card) :
    (((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U) ≤
      (((s.card : ℝ) - j - d) * ∑ T ∈ s.powersetCard j, r T) := by
  have hsum := sum_le_sum (s := s.powersetCard j)
    fun T ht => h T (mem_powersetCard.mp ht).1
  rw [← mul_sum, ← sum_erase_powersetCard_swap s j (fun i T => r T - r (insert i T))]
    at hsum
  simp_rw [sum_sub_distrib] at hsum
  rw [sum_erase_powersetCard s j r, sum_insert_powersetCard s j r, Nat.cast_sub hj] at hsum
  linarith only [hsum]

#print axioms drop_layer
end SubsetLayers

/-!
# Binomial limit on subset sums

This file gives the binomial limit for the sum of `r` on all subsets of `s`.
-/

namespace SubsetLayers
open Finset

private lemma layer_bound {I : Type} (s : Finset I) (d : ℕ) (r : Finset I → ℝ)
    (hd : d ≤ s.card)
    (hm : ∀ j : ℕ, j < s.card →
      (((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U) ≤
       (((s.card : ℝ) - j - d) * ∑ T ∈ s.powersetCard j, r T))
    (ha : ∀ j : ℕ, j < s.card →
      (((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U) ≤
       (((s.card : ℝ) - j) * ∑ T ∈ s.powersetCard j, r T)) :
    ∀ j : ℕ, j ≤ s.card →
      (∑ T ∈ s.powersetCard j, r T) ≤ (((s.card - d).choose j : ℕ) : ℝ) * r ∅ := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [Finset.powersetCard_zero]
  | succ j ih =>
      intro hjs
      have hjlt : j < s.card := Nat.lt_of_succ_le hjs
      have hih := ih (Nat.le_of_lt hjlt)
      have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      apply le_of_mul_le_mul_left _ hpos
      by_cases hle : j ≤ s.card - d
      · have hcoeff : (0 : ℝ) ≤ (s.card : ℝ) - j - d := by
          have hcast : ((j + d : ℕ) : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hcast
          linarith
        have hstep : ((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U ≤
            ((s.card : ℝ) - j - d) * ((((s.card - d).choose j : ℕ) : ℝ) * r ∅) :=
          (hm j hjlt).trans (mul_le_mul_of_nonneg_left hih hcoeff)
        have hsub : (s.card : ℝ) - j - d = ((s.card - d - j : ℕ) : ℝ) := by
          have h2 : ((s.card - d - j : ℕ) : ℝ) + ((j : ℕ) : ℝ) + ((d : ℕ) : ℝ) = (s.card : ℝ) := by
            exact_mod_cast (show s.card - d - j + j + d = s.card by omega)
          linarith
        have hchoose : (((s.card - d).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            (((s.card - d).choose j : ℕ) : ℝ) * ((s.card - d - j : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq (s.card - d) j
        have heq : ((s.card : ℝ) - j - d) * ((((s.card - d).choose j : ℕ) : ℝ) * r ∅) =
            ((j + 1 : ℕ) : ℝ) * ((((s.card - d).choose (j + 1) : ℕ) : ℝ) * r ∅) := by
          rw [hsub]
          calc
            ((s.card - d - j : ℕ) : ℝ) * ((((s.card - d).choose j : ℕ) : ℝ) * r ∅)
                = ((((s.card - d).choose j : ℕ) : ℝ) * ((s.card - d - j : ℕ) : ℝ)) * r ∅ := by
                  rw [← mul_assoc, mul_comm ((s.card - d - j : ℕ) : ℝ)]
            _ = ((((s.card - d).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * r ∅ := by
                  rw [hchoose]
            _ = ((j + 1 : ℕ) : ℝ) * ((((s.card - d).choose (j + 1) : ℕ) : ℝ) * r ∅) := by
                  rw [mul_comm (((s.card - d).choose (j + 1) : ℕ) : ℝ), mul_assoc]
        exact heq ▸ hstep
      · have hlt : s.card - d < j := Nat.lt_of_not_ge hle
        have hc0 : (s.card - d).choose j = 0 := Nat.choose_eq_zero_of_lt hlt
        have hc1 : (s.card - d).choose (j + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)
        have hih0 : (∑ T ∈ s.powersetCard j, r T) ≤ 0 := by
          simpa [hc0] using hih
        have hcoeff : (0 : ℝ) ≤ (s.card : ℝ) - j := by
          have hcast : (j : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hjlt)
          linarith
        have hstep : ((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U ≤ 0 := by
          calc
            ((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U
                ≤ ((s.card : ℝ) - j) * ∑ T ∈ s.powersetCard j, r T := ha j hjlt
            _ ≤ ((s.card : ℝ) - j) * 0 := mul_le_mul_of_nonneg_left hih0 hcoeff
            _ = 0 := mul_zero _
        simpa [hc1] using hstep

theorem binomial_limit {I : Type} [DecidableEq I] (s : Finset I) (d : ℕ) (r : Finset I → ℝ)
    (hd : d ≤ s.card)
    (hm : ∀ j : ℕ, j < s.card →
      (((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U) ≤
       (((s.card : ℝ) - j - d) * ∑ T ∈ s.powersetCard j, r T))
    (ha : ∀ j : ℕ, j < s.card →
      (((j + 1 : ℕ) : ℝ) * ∑ U ∈ s.powersetCard (j + 1), r U) ≤
       (((s.card : ℝ) - j) * ∑ T ∈ s.powersetCard j, r T)) :
    (∑ T ∈ s.powerset, r T) ≤ 2 ^ (s.card - d) * r ∅ := by
  have hpart : (∑ T ∈ s.powerset, r T) =
      ∑ j ∈ range (s.card + 1), ∑ T ∈ s.powersetCard j, r T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (s.card + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.powersetCard_eq_filter]
    · intro T hT
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))
  have hsum : (∑ j ∈ range (s.card + 1), ∑ T ∈ s.powersetCard j, r T) ≤
      ∑ j ∈ range (s.card + 1), (((s.card - d).choose j : ℕ) : ℝ) * r ∅ := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact layer_bound s d r hd hm ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hchoose_sum : (∑ j ∈ range (s.card + 1), (((s.card - d).choose j : ℕ) : ℝ)) =
      (2 : ℝ) ^ (s.card - d) := by
    have hnat : (∑ j ∈ range (s.card + 1), (s.card - d).choose j) = 2 ^ (s.card - d) := by
      rw [← Nat.sum_range_choose (s.card - d)]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
      exact Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hj)
    exact_mod_cast hnat
  calc
    (∑ T ∈ s.powerset, r T)
        = ∑ j ∈ range (s.card + 1), ∑ T ∈ s.powersetCard j, r T := hpart
    _ ≤ ∑ j ∈ range (s.card + 1), (((s.card - d).choose j : ℕ) : ℝ) * r ∅ := hsum
    _ = (∑ j ∈ range (s.card + 1), (((s.card - d).choose j : ℕ) : ℝ)) * r ∅ := by
          rw [Finset.sum_mul]
    _ = 2 ^ (s.card - d) * r ∅ := by rw [hchoose_sum]

end SubsetLayers

namespace SubsetLayers
open Finset

/-- A fair subset leaves at most a fraction `2⁻ᵈ` of the initial excess above `b`. -/
theorem fair_subset {I : Type} [DecidableEq I] (s : Finset I) (d : ℕ)
    (r : Finset I → ℝ) (b : ℝ) (hd : d ≤ s.card)
    (ha : ∀ T ⊆ s, ∀ i ∈ s \ T, r (insert i T) ≤ r T)
    (hg : ∀ T ⊆ s, (d : ℝ) * (r T - b) ≤ ∑ i ∈ s \ T, (r T - r (insert i T))) :
    (∑ T ∈ s.powerset, r T) ≤ 2 ^ s.card * b + 2 ^ (s.card - d) * (r ∅ - b) := by
  have hsum (T : Finset I) :
      (∑ i ∈ s \ T, (r T - b - (r (insert i T) - b))) =
        ∑ i ∈ s \ T, (r T - r (insert i T)) := by simp [sub_sub_sub_cancel_right]
  have h := binomial_limit s d (fun T => r T - b) hd
    (fun j hj => drop_layer s d (fun T => r T - b)
      (fun T hT => by rw [hsum]; exact hg T hT) j hj.le)
    (fun j hj => by
      have hh := drop_layer s 0 (fun T => r T - b) (fun T hT => by
        rw [hsum, Nat.cast_zero, zero_mul]
        exact sum_nonneg fun i hi => sub_nonneg.mpr (ha T hT i hi)) j hj.le
      simpa only [Nat.cast_zero, sub_zero] using hh)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h
  exact sub_le_iff_le_add'.mp h

#print axioms fair_subset

end SubsetLayers
