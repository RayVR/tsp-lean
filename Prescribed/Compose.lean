import Prescribed.SpliceCost
import CycleMidpoint.Blocks

/-!
# Cancellation of the two boundary charges

The common splice lemma supplies the price calculation.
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
  have hother : star (sideGraph g Sᶜ) none = K := other_root g S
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
  have hcut : X ∩ K = Y ∩ K := hXroot.trans rfl
  obtain ⟨hZeven, hZaway, hZleft, hZright, hDroot⟩ :=
    splice_walk_data s a hXeven hYeven hcut hXaway hYaway hFroot hXloop hYloop
  let Z := (X \ K) ∪ Y
  let D := F ∪ H
  have hZloop : ∀ e ∈ Z ∪ D, (g e).1 ≠ (g e).2 := by
    intro e he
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
  have hXcost' :
      3 * ((∑ e ∈ X, wi e) + 2 * ∑ e ∈ F, wi e) + d +
          ∑ v : S, p v.val *
            (portCharge (X ∩ star (sideGraph g S) (some v)).card : ℝ) ≤
        2 * (∑ e, wi e) +
          d * (portCharge (Y ∩ star (sideGraph g S) none).card : ℝ) +
          ∑ v : S, p v.val := by
    rw [show Y ∩ star (sideGraph g S) none = C by rfl]
    simpa [pi] using hXcost
  have hYcost' :
      3 * ((∑ e ∈ Y, wo e) + 2 * ∑ e ∈ H, wo e) + b +
          d * (portCharge (Y ∩ star (sideGraph g S) none).card : ℝ) +
          ∑ v : ↥(Sᶜ), p v.val *
            (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) ≤
        2 * (∑ e, wo e) + b * (portCharge P.card : ℝ) + d +
          ∑ v : ↥(Sᶜ), p v.val := by
    change 3 * ((∑ e ∈ Y, wo e) + 2 * ∑ e ∈ H, wo e) + b +
        d * (portCharge (Y ∩ K).card : ℝ) +
        ∑ v : ↥(Sᶜ), p v.val *
          (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) ≤
      2 * (∑ e, wo e) + b * (portCharge P.card : ℝ) + d +
        ∑ v : ↥(Sᶜ), p v.val
    rw [Fintype.sum_option] at hYcost
    rw [hother] at hYcost
    simpa [po, add_assoc] using hYcost
  refine ⟨Z, D, hZloop, hZeven, ?_, hDroot hHroot, hZaway, ?_⟩
  · change Z ∩ star g a.val = P
    exact (hZright a).trans hYroot
  · simpa [Z, D] using
      splice_price_bound p hXloop hYloop hFroot hZleft hZright hXcost' hYcost'

#print axioms ChargedWalks.splice

end
end RailBridge.Paired
