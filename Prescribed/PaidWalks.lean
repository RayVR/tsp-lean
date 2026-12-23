import Prescribed.SpliceCost
import PairCore

/-!
# Walks with a price at each vertex

The extra term records a saving that remains after substitutions.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Each nonnegative vertex price pays for its local port charge. -/
def PaidWalks (g : E → V × V) (w : E → ℝ) (t : ℝ) : Prop :=
  ∀ p : V → ℝ, (∀ v, 0 ≤ p v) →
    ∃ X F : Finset E, (∀ e ∈ X ∪ F, (g e).1 ≠ (g e).2) ∧
      EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + t +
        ∑ v, p v * (portCharge (X ∩ star g v).card : ℝ) ≤
      2 * (∑ e, w e) + ∑ v, p v

/-- Substitute a charged interior into a paid exterior. -/
theorem PaidWalks.splice {g : E → V × V} {S : Finset V} {w : E → ℝ} {d t : ℝ}
    (s : S) (a : ↥(Sᶜ)) (hd : 0 ≤ d)
    (hi : ChargedWalks (sideGraph g S) none
      (fun e ↦ if e ∈ inside g S then w e else 0) d)
    (ho : PaidWalks (sideGraph g Sᶜ)
      (fun e ↦ if e ∈ inside g S then 0 else w e) t) :
    PaidWalks g w t := by
  let wi : E → ℝ := fun e ↦ if e ∈ inside g S then w e else 0
  let wo : E → ℝ := fun e ↦ if e ∈ inside g S then 0 else w e
  change ChargedWalks (sideGraph g S) none wi d at hi
  change PaidWalks (sideGraph g Sᶜ) wo t at ho
  intro p hp
  let po : Option ↥(Sᶜ) → ℝ := Option.elim' d (fun v ↦ p v.val)
  have hpo : ∀ v, 0 ≤ po v := by
    rintro (_ | v)
    · exact hd
    · exact hp v.val
  obtain ⟨Y, H, hYloop, hYeven, hYconn, hYcost⟩ := ho po hpo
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
  have hXonly : ∀ e ∈ X, (sideGraph g S e).1 ≠ (sideGraph g S e).2 := by
    intro e he
    exact hXloop e (mem_union_left _ he)
  have hYonly : ∀ e ∈ Y, (sideGraph g Sᶜ e).1 ≠ (sideGraph g Sᶜ e).2 := by
    intro e he
    exact hYloop e (mem_union_left _ he)
  have hZeven := splice_evenState hXeven hYeven hcut hXonly hYonly
  have hZleft := fun v : S ↦ splice_star_left hcut hYonly v
  have hZright := fun v : ↥(Sᶜ) ↦ splice_star_right (Y := Y) hXonly v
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
  have hZconn : Connected g (Z ∪ D) := by
    intro f hf u v
    let fi : Option S → Bool := Option.elim' (f s.val) (fun z ↦ f z.val)
    have hfi (z : V) (hz : z ∈ S) : fi (sideVertex S z) = f z := by
      rw [side_some S (⟨z, hz⟩ : S)]
      rfl
    have hinside : ∀ p q : S, f p.val = f q.val := by
      intro q r
      have hqr := hXaway fi (by
        intro e he he₁ he₂
        have heK : e ∉ K := by simp [K, star, he₁, he₂]
        have hpS : (g e).1 ∈ S := Classical.byContradiction fun hn ↦
          he₁ (side_none S hn)
        have hqS : (g e).2 ∈ S := Classical.byContradiction fun hn ↦
          he₂ (side_none S hn)
        change fi (sideVertex S (g e).1) = fi (sideVertex S (g e).2)
        rw [hfi _ hpS, hfi _ hqS]
        apply hf e
        rcases mem_union.mp he with heX | heF
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨heX, heK⟩))
        · exact mem_union_right _ (mem_union_left _ heF))
        (some q) (some r) (by simp) (by simp)
      simpa [fi] using hqr
    let fo : Option ↥(Sᶜ) → Bool := Option.elim' (f s.val) (fun z ↦ f z.val)
    have hfo (z : V) : fo (sideVertex Sᶜ z) = f z := by
      by_cases hz : z ∈ S
      · rw [side_none Sᶜ (by simpa using hz)]
        exact hinside s ⟨z, hz⟩
      · have hz' : z ∈ Sᶜ := mem_compl.mpr hz
        rw [side_some Sᶜ (⟨z, hz'⟩ : ↥(Sᶜ))]
        rfl
    have hfoEdge : ∀ e ∈ Y ∪ H,
        fo (sideGraph g Sᶜ e).1 = fo (sideGraph g Sᶜ e).2 := by
      intro e he
      simp only [sideGraph, hfo]
      apply hf e
      rcases mem_union.mp he with heY | heH
      · exact mem_union_left _ (mem_union_right _ heY)
      · exact mem_union_right _ (mem_union_right _ heH)
    have hroot (x : V) : f a.val = f x := by
      have h := hYconn fo hfoEdge (some a) (sideVertex Sᶜ x)
      simpa [fo, hfo] using h
    exact (hroot u).symm.trans (hroot v)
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
      3 * ((∑ e ∈ Y, wo e) + 2 * ∑ e ∈ H, wo e) + t +
          d * (portCharge (Y ∩ star (sideGraph g S) none).card : ℝ) +
          ∑ v : ↥(Sᶜ), p v.val *
            (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) ≤
        2 * (∑ e, wo e) + 0 + d + ∑ v : ↥(Sᶜ), p v.val := by
    change 3 * ((∑ e ∈ Y, wo e) + 2 * ∑ e ∈ H, wo e) + t +
        d * (portCharge (Y ∩ K).card : ℝ) +
        ∑ v : ↥(Sᶜ), p v.val *
          (portCharge (Y ∩ star (sideGraph g Sᶜ) (some v)).card : ℝ) ≤
      2 * (∑ e, wo e) + 0 + d + ∑ v : ↥(Sᶜ), p v.val
    rw [Fintype.sum_option] at hYcost
    rw [hother] at hYcost
    simpa [po, add_assoc] using hYcost
  refine ⟨Z, D, hZloop, hZeven, hZconn, ?_⟩
  simpa [Z, D] using
    splice_price_bound p hXloop hYloop hFroot hZleft hZright hXcost' hYcost'

#print axioms PaidWalks.splice

variable {g : E → V × V}

/-- Lift a paid walk from the loopless trim when every removed loop has zero price. -/
theorem paid_of_trim {t : ℝ} {w : E → ℝ}
    (hw : ∀ e, (g e).1 = (g e).2 → w e = 0)
    (h : PaidWalks
      (fun e : {e : E // (g e).1 ≠ (g e).2} => g e.val)
      (fun e => w e.val) t) :
    PaidWalks g w t := by
  let D := {e : E // (g e).1 ≠ (g e).2}
  let G := fun e : D => g e.val
  have hstar (v : V) : (star G v).image Subtype.val = star g v := star_trim_image v
  intro p hp
  obtain ⟨X, F, hnonloop, hstate, hconn, hcost⟩ := h p hp
  refine ⟨X.image Subtype.val, F.image Subtype.val, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨d, _, rfl⟩ := mem_image.mp he
      exact d.property
    · obtain ⟨d, _, rfl⟩ := mem_image.mp he
      exact d.property
  · intro f
    rw [sum_image Subtype.val_injective.injOn]
    exact hstate f
  · intro f hf u v
    apply hconn f
    intro d hd
    apply hf d.val
    rcases mem_union.mp hd with hd | hd
    · exact mem_union_left _ (mem_image_of_mem _ hd)
    · exact mem_union_right _ (mem_image_of_mem _ hd)
  · have hXstar (v : V) :
        ((X.image Subtype.val) ∩ star g v).card = (X ∩ star G v).card := by
      rw [← hstar, ← image_inter _ _ Subtype.val_injective,
        card_image_of_injective _ Subtype.val_injective]
    have htotal : (∑ d : D, w d.val) = ∑ e : E, w e := by
      rw [← sum_image Subtype.val_injective.injOn]
      refine sum_subset (subset_univ _) fun e _ he => ?_
      have heq : (g e).1 = (g e).2 := by
        by_contra hne
        exact he (mem_image.mpr ⟨⟨e, hne⟩, mem_univ _, rfl⟩)
      exact hw e heq
    rw [sum_image Subtype.val_injective.injOn,
      sum_image Subtype.val_injective.injOn]
    simp_rw [hXstar]
    rw [← htotal]
    exact hcost

#print axioms paid_of_trim

end
end RailBridge.Paired
