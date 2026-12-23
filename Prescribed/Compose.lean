import Prescribed.Splice
import Prescribed.Charge
import CycleMidpoint.Blocks

/-!
# Cancellation of the two boundary charges

The exterior assigns price d to the vertex for the interior.
The interior has charge d at its root.
The two occurrences of d times the pattern charge cancel exactly.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : Finset V}

theorem ChargedWalks.splice {w : E → ℝ} {b d : ℝ}
    (s : S) (a : ↥(Sᶜ)) (hd : 0 ≤ d)
    (hi : ChargedWalks (sideGraph g S) none
      (fun e ↦ if e ∈ inside g S then w e else 0) d)
    (ho : ChargedWalks (sideGraph g Sᶜ) (some a)
      (fun e ↦ if e ∈ inside g S then 0 else w e) b) :
    ChargedWalks g a.val w b := by
  let wi : E → ℝ := fun e ↦ if e ∈ inside g S then w e else 0
  let wo : E → ℝ := fun e ↦ if e ∈ inside g S then 0 else w e
  change ChargedWalks (sideGraph g S) none wi d at hi
  change ChargedWalks (sideGraph g Sᶜ) (some a) wo b at ho
  intro p hp hpa P hP hPeven
  let po : Option ↥(Sᶜ) → ℝ := Option.elim' d (fun v ↦ p v.val)
  have hpo : ∀ v, 0 ≤ po v := by
    rintro (_ | v)
    · exact hd
    · exact hp v.val
  have hpoa : po (some a) = 0 := by simp [po, hpa]
  have hP' : P ⊆ star (sideGraph g Sᶜ) (some a) := by
    rw [side_star]
    exact hP
  obtain ⟨Y, H, hYloop, hYeven, hYroot, hHroot, hYaway, hYcost⟩ :=
    ho po hpo hpoa P hP' hPeven
  let K := star (sideGraph g S) none
  have hother : star (sideGraph g Sᶜ) none = K := by
    exact other_root g S
  let C := Y ∩ K
  have hCeven : Even C.card := by
    have h := CycleMidpoint.degree_even hYeven none
    rw [hother] at h
    exact h
  let pi : Option S → ℝ := Option.elim' 0 (fun v ↦ p v.val)
  have hpi : ∀ v, 0 ≤ pi v := by
    rintro (_ | v)
    · exact le_rfl
    · exact hp v.val
  have hpiz : pi none = 0 := by simp [pi]
  have hCsub : C ⊆ star (sideGraph g S) none := inter_subset_right
  obtain ⟨X, F, hXloop, hXeven, hXroot, hFroot, hXaway, hXcost⟩ :=
    hi pi hpi hpiz C hCsub hCeven
  have hcut : X ∩ K = Y ∩ K := by
    exact hXroot.trans rfl
  have hsplice := splice_walk_data s a hXeven hYeven hcut hXaway hYaway hFroot
    hXloop hYloop
  obtain ⟨hZeven, hZaway, hZleft, hZright, hDroot⟩ := hsplice
  let Z := (X \ K) ∪ Y
  let D := F ∪ H
  refine ⟨Z, D, ?_, hZeven, ?_, hDroot hHroot, hZaway, ?_⟩
  · intro e he
    rcases mem_union.mp he with heZ | heD
    · rcases mem_union.mp heZ with heX | heY
      · intro heq
        exact hXloop e (mem_union_left _ (mem_sdiff.mp heX).1) (by simp [sideGraph, heq])
      · intro heq
        exact hYloop e (mem_union_left _ heY) (by simp [sideGraph, heq])
    · rcases mem_union.mp heD with heF | heH
      · intro heq
        exact hXloop e (mem_union_right _ heF) (by simp [sideGraph, heq])
      · intro heq
        exact hYloop e (mem_union_right _ heH) (by simp [sideGraph, heq])
  · change Z ∩ star g a.val = P
    exact (hZright a).trans hYroot
  · change 3 * ((∑ e ∈ Z, w e) + 2 * ∑ e ∈ D, w e) + b +
        ∑ v, p v * (portCharge (Z ∩ star g v).card : ℝ) ≤
      2 * (∑ e, w e) + b * (portCharge P.card : ℝ) + ∑ v, p v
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
    have hwiX : (∑ e ∈ X, wi e) = ∑ e ∈ X \ K, w e := by
      have hsub : (∑ e ∈ X \ K, wi e) = ∑ e ∈ X, wi e := by
        apply sum_subset sdiff_subset
        intro e heX heD
        have heK : e ∈ K := Classical.byContradiction fun heK ↦
          heD (mem_sdiff.mpr ⟨heX, heK⟩)
        have hnI : e ∉ inside g S := by
          intro heI
          obtain ⟨h₁, h₂⟩ := mem_inside.mp heI
          have hroot := heK
          simp [K, star, sideGraph, sideVertex, h₁, h₂] at hroot
        simp only [wi]
        rw [if_neg hnI]
      rw [← hsub]
      apply sum_congr rfl
      intro e he
      simp only [wi]
      rw [if_pos (hXinside he)]
    have hwiF : (∑ e ∈ F, wi e) = ∑ e ∈ F, w e := by
      apply sum_congr rfl
      intro e he
      simp only [wi]
      rw [if_pos (hFinside he)]
    have hwoY : (∑ e ∈ Y, wo e) = ∑ e ∈ Y, w e := by
      apply sum_congr rfl
      intro e he
      have hnI : e ∉ inside g S := by
        intro heI
        obtain ⟨h₁, h₂⟩ := mem_inside.mp heI
        exact hYonly e he (by simp [sideGraph, sideVertex, h₁, h₂])
      simp only [wo]
      rw [if_neg hnI]
    have hwoH : (∑ e ∈ H, wo e) = ∑ e ∈ H, w e := by
      apply sum_congr rfl
      intro e he
      have hnI : e ∉ inside g S := by
        intro heI
        obtain ⟨h₁, h₂⟩ := mem_inside.mp heI
        exact hYloop e (mem_union_right _ he)
          (by simp [sideGraph, sideVertex, h₁, h₂])
      simp only [wo]
      rw [if_neg hnI]
    have hZweight : (∑ e ∈ Z, w e) = (∑ e ∈ X, wi e) + ∑ e ∈ Y, wo e := by
      dsimp [Z]
      rw [sum_union hXY, hwiX, hwoY]
    have hDweight : (∑ e ∈ D, w e) = (∑ e ∈ F, wi e) + ∑ e ∈ H, wo e := by
      dsimp [D]
      rw [sum_union hFH, hwiF, hwoH]
    have htotal : (∑ e, wi e) + ∑ e, wo e = ∑ e, w e := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      simp only [wi, wo]
      split <;> simp
    have hpiSum :
        (∑ v : Option S, pi v * (portCharge (X ∩ star (sideGraph g S) v).card : ℝ)) =
          ∑ v : S, p v.val *
            (portCharge (X ∩ star (sideGraph g S) (some v)).card : ℝ) := by
      rw [Fintype.sum_option]
      simp [pi]
    have hpoSum :
        (∑ v : Option ↥(Sᶜ), po v *
          (portCharge (Y ∩ star (sideGraph g Sᶜ) v).card : ℝ)) =
          d * (portCharge C.card : ℝ) +
            ∑ v : ↥(Sᶜ), p v.val *
              (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) := by
      rw [Fintype.sum_option, hother]
      simp [po, C]
    have hpSum := sum_shores S p
    have hpiTotal : (∑ v, pi v) = ∑ v : S, p v.val := by
      rw [Fintype.sum_option]
      simp [pi]
    have hpoTotal : (∑ v, po v) = d + ∑ v : ↥(Sᶜ), p v.val := by
      rw [Fintype.sum_option]
      simp [po]
    have hcharge :
        (∑ v, p v * (portCharge (Z ∩ star g v).card : ℝ)) =
          (∑ v : S, p v.val *
            (portCharge (X ∩ star (sideGraph g S) (some v)).card : ℝ)) +
          ∑ v : ↥(Sᶜ), p v.val *
            (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) := by
      rw [← sum_add_sum_compl S]
      apply congrArg₂ (fun x y : ℝ ↦ x + y)
      · rw [← sum_coe_sort S]
        apply sum_congr rfl
        intro v _
        rw [show Z ∩ star g v.val = X ∩ star (sideGraph g S) (some v) by
          simpa [Z, K] using hZleft v]
      · rw [← sum_coe_sort Sᶜ]
        apply sum_congr rfl
        intro v _
        rw [show Z ∩ star g v.val = Y ∩ star (sideGraph g Sᶜ) (some v) by
          simpa [Z, K] using hZright v]
    rw [hZweight, hDweight]
    linarith only [hXcost, hYcost, htotal, hpiSum, hpoSum, hpSum, hpiTotal,
      hpoTotal, hcharge]

#print axioms ChargedWalks.splice

end
end RailBridge.Paired
