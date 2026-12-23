import Prescribed.Splice
import Prescribed.Charge

/-!
# The common price calculation for a splice

The interior boundary charge cancels the exterior price at the contracted vertex.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V}

/-- Combine two normalized price bounds after the structural splice. -/
theorem splice_price_bound
    {X F Y H : Finset E} {w : E → ℝ} {d l r : ℝ} (p : V → ℝ)
    (hXloop : ∀ e ∈ X ∪ F, (sideGraph g S e).1 ≠ (sideGraph g S e).2)
    (hYloop : ∀ e ∈ Y ∪ H, (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2)
    (hFroot : Disjoint F (star (sideGraph g S) none))
    (hleft : ∀ v : S,
      ((X \ star (sideGraph g S) none) ∪ Y) ∩ star g v.val =
        X ∩ star (sideGraph g S) (some v))
    (hright : ∀ v : ↥(Sᶜ),
      ((X \ star (sideGraph g S) none) ∪ Y) ∩ star g v.val =
        Y ∩ star (sideGraph g Sᶜ) (some v))
    (hXcost :
      3 * ((∑ e ∈ X, if e ∈ inside g S then w e else 0) +
          2 * ∑ e ∈ F, if e ∈ inside g S then w e else 0) + d +
          ∑ v : S, p v.val *
            (portCharge (X ∩ star (sideGraph g S) (some v)).card : ℝ) ≤
        2 * (∑ e, if e ∈ inside g S then w e else 0) +
          d * (portCharge (Y ∩ star (sideGraph g S) none).card : ℝ) +
          ∑ v : S, p v.val)
    (hYcost :
      3 * ((∑ e ∈ Y, if e ∈ inside g S then 0 else w e) +
          2 * ∑ e ∈ H, if e ∈ inside g S then 0 else w e) + l +
          d * (portCharge (Y ∩ star (sideGraph g S) none).card : ℝ) +
          ∑ v : ↥(Sᶜ), p v.val *
            (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) ≤
        2 * (∑ e, if e ∈ inside g S then 0 else w e) + r + d +
          ∑ v : ↥(Sᶜ), p v.val) :
    3 * ((∑ e ∈ (X \ star (sideGraph g S) none) ∪ Y, w e) +
        2 * ∑ e ∈ F ∪ H, w e) + l +
        ∑ v, p v *
          (portCharge ((((X \ star (sideGraph g S) none) ∪ Y) ∩ star g v).card) : ℝ) ≤
      2 * (∑ e, w e) + r + ∑ v, p v := by
  let K := star (sideGraph g S) none
  have hXonly : ∀ e ∈ X, (sideGraph g S e).1 ≠ (sideGraph g S e).2 := by
    intro e he
    exact hXloop e (mem_union_left _ he)
  have hYonly : ∀ e ∈ Y, (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2 := by
    intro e he
    exact hYloop e (mem_union_left _ he)
  have hFinside : F ⊆ inside g S := by
    intro e he
    apply inside_side_of_not_root (T := X ∪ F) (mem_union_right _ he) hXloop
    exact fun heK ↦ disjoint_left.mp hFroot he heK
  have hXinside : X \ K ⊆ inside g S := by
    intro e he
    exact inside_side_of_not_root (mem_sdiff.mp he).1 hXonly (mem_sdiff.mp he).2
  have hYoutside : Y \ K ⊆ inside g Sᶜ := by
    intro e he
    apply inside_side_of_not_root (S := Sᶜ) (mem_sdiff.mp he).1 hYonly
    rw [other_root]
    exact (mem_sdiff.mp he).2
  have hHoutside : H \ K ⊆ inside g Sᶜ := by
    intro e he
    apply inside_side_of_not_root (S := Sᶜ)
      (mem_union_right Y (mem_sdiff.mp he).1) hYloop
    rw [other_root]
    exact (mem_sdiff.mp he).2
  have hXY : Disjoint (X \ K) Y := by
    rw [disjoint_left]
    intro e heX heY
    have heK : e ∉ K := (mem_sdiff.mp heX).2
    have heYo : e ∈ Y \ K := mem_sdiff.mpr ⟨heY, heK⟩
    have heI := mem_inside.mp (hXinside heX)
    have heO := mem_inside.mp (hYoutside heYo)
    exact mem_compl.mp heO.1 heI.1
  have hFH : Disjoint F H := by
    rw [disjoint_left]
    intro e heF heH
    have heK : e ∉ K := fun heK ↦ disjoint_left.mp hFroot heF heK
    have heHo : e ∈ H \ K := mem_sdiff.mpr ⟨heH, heK⟩
    have heI := mem_inside.mp (hFinside heF)
    have heO := mem_inside.mp (hHoutside heHo)
    exact mem_compl.mp heO.1 heI.1
  have hwiX : (∑ e ∈ X, if e ∈ inside g S then w e else 0) =
      ∑ e ∈ X \ K, w e := by
    have hsub : (∑ e ∈ X \ K, if e ∈ inside g S then w e else 0) =
        ∑ e ∈ X, if e ∈ inside g S then w e else 0 := by
      apply sum_subset sdiff_subset
      intro e heX heD
      have heK : e ∈ K := Classical.byContradiction fun heK ↦
        heD (mem_sdiff.mpr ⟨heX, heK⟩)
      have hnI : e ∉ inside g S := by
        intro heI
        obtain ⟨h₁, h₂⟩ := mem_inside.mp heI
        have hroot := heK
        simp [K, star, sideGraph, sideVertex, h₁, h₂] at hroot
      rw [if_neg hnI]
    rw [← hsub]
    apply sum_congr rfl
    intro e he
    rw [if_pos (hXinside he)]
  have hwiF : (∑ e ∈ F, if e ∈ inside g S then w e else 0) = ∑ e ∈ F, w e := by
    apply sum_congr rfl
    intro e he
    rw [if_pos (hFinside he)]
  have hwoY : (∑ e ∈ Y, if e ∈ inside g S then 0 else w e) = ∑ e ∈ Y, w e := by
    apply sum_congr rfl
    intro e he
    have hnI : e ∉ inside g S := by
      intro heI
      obtain ⟨h₁, h₂⟩ := mem_inside.mp heI
      exact hYonly e he (by simp [sideGraph, sideVertex, h₁, h₂])
    rw [if_neg hnI]
  have hwoH : (∑ e ∈ H, if e ∈ inside g S then 0 else w e) = ∑ e ∈ H, w e := by
    apply sum_congr rfl
    intro e he
    have hnI : e ∉ inside g S := by
      intro heI
      obtain ⟨h₁, h₂⟩ := mem_inside.mp heI
      exact hYloop e (mem_union_right _ he) (by simp [sideGraph, sideVertex, h₁, h₂])
    rw [if_neg hnI]
  have hZweight : (∑ e ∈ (X \ K) ∪ Y, w e) =
      (∑ e ∈ X, if e ∈ inside g S then w e else 0) +
        ∑ e ∈ Y, if e ∈ inside g S then 0 else w e := by
    rw [sum_union hXY, hwiX, hwoY]
  have hDweight : (∑ e ∈ F ∪ H, w e) =
      (∑ e ∈ F, if e ∈ inside g S then w e else 0) +
        ∑ e ∈ H, if e ∈ inside g S then 0 else w e := by
    rw [sum_union hFH, hwiF, hwoH]
  have htotal : (∑ e, if e ∈ inside g S then w e else 0) +
      (∑ e, if e ∈ inside g S then 0 else w e) = ∑ e, w e := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split <;> simp
  have hcharge :
      (∑ v, p v *
        (portCharge ((((X \ K) ∪ Y) ∩ star g v).card) : ℝ)) =
        (∑ v : S, p v.val *
          (portCharge (X ∩ star (sideGraph g S) (some v)).card : ℝ)) +
        ∑ v : ↥(Sᶜ), p v.val *
          (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) := by
    rw [← sum_add_sum_compl S]
    apply congrArg₂ (fun x y : ℝ ↦ x + y)
    · rw [← sum_coe_sort S]
      apply sum_congr rfl
      intro v _
      rw [hleft v]
    · rw [← sum_coe_sort Sᶜ]
      apply sum_congr rfl
      intro v _
      rw [hright v]
  have hpSum := sum_shores S p
  change 3 * ((∑ e ∈ (X \ K) ∪ Y, w e) + 2 * ∑ e ∈ F ∪ H, w e) + l +
      ∑ v, p v * (portCharge ((((X \ K) ∪ Y) ∩ star g v).card) : ℝ) ≤
    2 * (∑ e, w e) + r + ∑ v, p v
  rw [hZweight, hDweight]
  linarith only [hXcost, hYcost, htotal, hcharge, hpSum]

#print axioms splice_price_bound

end
end RailBridge.Paired
