import IntegralLoads
import TriangleMatching
import LineCore
import CubicDarts
import CubicCuts

/-!
# Integral covers from cubic matching prices

A signed price bound gives a rational matching distribution. Clearing its
denominators gives an equal-weight cover at one positive integral scale.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev ValidMatching (R : Equiv.Perm (I × Bool)) :=
  {D : Finset I // Matching R D}

private def matchingLoad (R : Equiv.Perm (I × Bool))
    (D : ValidMatching R) (i : I) : ℕ :=
  if i ∈ D.1 then 1 else 0

/-- A cubic incidence system with the four-crossing condition has an exact
perfect-matching cover at one positive scale. -/
theorem exists_matching_cover
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ k : ℕ, 0 < k ∧ Cover R k := by
  classical
  obtain ⟨k, hk, f, hf⟩ := uniform_load 3 (by decide)
    (matchingLoad R) (fun _ : I ↦ 1) (by
      intro w hw
      obtain ⟨D, hD, hcost⟩ := RailBridge.cheap_triangle_matching R hR h4 htri
        (fun p ↦ w p.1 / 2) (fun _ ↦ 0)
        (fun p ↦ div_nonneg (hw p.1) (by norm_num)) (fun _ ↦ le_rfl)
      let M : ValidMatching R := ⟨D, hD⟩
      refine ⟨M, ?_⟩
      have hleft :
          (∑ p : I × Bool, if p.1 ∈ D then w p.1 / 2 else 0) =
            ∑ i ∈ D, w i := by
        rw [Fintype.sum_prod_type]
        calc
          (∑ i, ∑ q : Bool, if (i, q).1 ∈ D then w (i, q).1 / 2 else 0) =
              ∑ i, if i ∈ D then w i else 0 := by
            apply sum_congr rfl
            intro i _
            rw [Fintype.sum_bool]
            by_cases hi : i ∈ D <;> simp [hi]
          _ = _ := by
            rw [← sum_filter]
            simp
      have hright : (∑ p : I × Bool, w p.1 / 2) = ∑ i, w i := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_bool]
        ring
      simp only [sub_zero] at hcost
      rw [hleft, hright] at hcost
      norm_num only [Nat.cast_one, Nat.cast_ofNat]
      have hload : (∑ i, (matchingLoad R M i : ℝ) * w i) =
          ∑ i ∈ D, w i := by
        simp only [matchingLoad, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          ite_mul, one_mul, zero_mul]
        rw [← sum_filter]
        simp [M]
      rw [hload, ← mul_sum]
      linarith)
  let D : Fin (3 * k) → Finset I := fun j ↦ (f j).1
  have hD : ∀ j, Matching R (D j) := fun j ↦ (f j).2
  have hle (i : I) : (univ.filter fun j ↦ i ∈ D j).card ≤ k := by
    have hi := hf i
    simp only [mul_one] at hi
    simp only [matchingLoad] at hi
    rw [← card_filter] at hi
    simpa only [D] using hi
  refine ⟨k, hk, D, hD, ?_⟩
  exact cover_exact (Fintype.card_fin _) D hD hle

/-- The integral matching cover gives an integral split cover at the same scale. -/
theorem exists_split_cover
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ k : ℕ, 0 < k ∧ LineCore.SplitCover R k := by
  obtain ⟨k, hk, hcover⟩ := exists_matching_cover R hR h4 htri
  exact ⟨k, hk, (LineCore.split_cover_iff hR htri h4).2 hcover⟩

/-- A connected bridgeless cubic graph has an integral split cover after one
positive scaling. -/
theorem exists_bridgeless_cubic_split_cover
    {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3) (hc : G.Connected)
    (hb : ∀ e, ¬ G.IsBridge e) :
    ∃ (d : (↑G.edgeSet × Bool) ≃ G.Dart)
      (R : Equiv.Perm (↑G.edgeSet × Bool)) (k : ℕ),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      (∀ p, p.1 ≠ (R p).1) ∧
      (∀ p, R (R (R p)) = p) ∧
      Simple R ∧
      (∀ p q, Same R p q ↔ (d p).fst = (d q).fst) ∧
      0 < k ∧ LineCore.SplitCover R k := by
  obtain ⟨d, R, he, ht, hR, htri, hs, hsame⟩ := exists_cubic_darts hg
  have h4 := cubic_four hc hb d R he ht htri hsame
  obtain ⟨k, hk, hcover⟩ := exists_split_cover R hR h4 htri
  exact ⟨d, R, k, he, ht, hR, htri, hs, hsame, hk, hcover⟩

#print axioms exists_matching_cover
#print axioms exists_split_cover
#print axioms exists_bridgeless_cubic_split_cover

end

end RailBridge.Subdivision
