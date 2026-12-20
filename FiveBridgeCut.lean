import FivePure

/-!
# Site separators on a five-port network

On a 3-vertex-connected site graph, an active cut with even port counts
has three or more mixed sites and bridge links.
-/

namespace CircuitSwitch

open Finset
open scoped Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {q : (I × Fin 5) ≃ (E × Bool)} {M : Finset E}

private theorem flat_eq_zero {x : Fin 4 → Bool} (hf : Flat x) (k : Fin 4) : x k = x 0 := by
  fin_cases k
  · rfl
  · exact hf.1.symm
  · exact hf.2.1.symm
  · exact hf.2.2.symm

/-- An active cut with even port counts on a 3-vertex-connected site graph
has three or more mixed sites and bridge links. -/
theorem Marked.bridge_cut (hm : Marked q M) (hs : Simple (fun z => (q.symm z).1))
    (ha : After (fun z => (q.symm z).1) ∅)
    (g : E → Bool) (hg : ActiveCut (active q) g) (he : ∀ i, Even (ones (g ∘ active q i)))
    (u : I → Fin 4) :
    let f := fun i => g (active q i (u i))
    3 ≤ (univ.filter fun i => ¬Flat (g ∘ active q i)).card +
      (univ.filter fun e : ↥M =>
        f (q.symm (e.val,false)).1 ≠ f (q.symm (e.val,true)).1).card := by
  intro f
  let s : E × Bool → I := fun z => (q.symm z).1
  let X := univ.filter fun i => ¬Flat (g ∘ active q i)
  let Y := univ.filter fun e : ↥M => f (s (e.val,false)) ≠ f (s (e.val,true))
  let P (b : Bool) := univ.filter fun i => ∀ k : Fin 4, g (active q i k) = b
  change 3 ≤ X.card + Y.card
  by_contra hlt
  have hx : X.card ≤ 2 := by omega
  have hY : Y.card ≤ 2 := by omega
  have hpure (b : Bool) : 3 ≤ (P b).card := hm.three_pure hs g hg he hx b
  have hf_pure {b : Bool} {i : I} (hi : i ∈ P b) : f i = b := (mem_filter.mp hi).2 (u i)
  let R := Y.image fun e : ↥M => s (e.val,false)
  have hRcard : R.card ≤ Y.card := card_image_le
  have hkeep (b : Bool) : (P b \ R).Nonempty :=
    sdiff_nonempty_of_card_lt_card (lt_of_lt_of_le (by omega : R.card < 3) (hpure b))
  let A := P false \ R
  let B := P true \ R
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro i hiA hiB
    have h0 := (mem_filter.mp (mem_sdiff.mp hiA).1).2 0
    have h1 := (mem_filter.mp (mem_sdiff.mp hiB).1).2 0
    rw [h0] at h1
    cases h1
  have hnoedge : ∀ e ∉ (∅ : Finset E), ∀ b, s (e,b) ∈ A → s (e,!b) ∉ B := by
    intro e _ b hAb hBb
    have hAp : s (e,b) ∈ P false := (mem_sdiff.mp hAb).1
    have hBp : s (e,!b) ∈ P true := (mem_sdiff.mp hBb).1
    have heM : e ∈ M := Classical.byContradiction fun hnotM => by
      obtain ⟨i, k, hi⟩ := hm.single e b hnotM
      obtain ⟨j, l, hj⟩ := hm.single e (!b) hnotM
      have his : s (e,b) = i := by simp [s, ← hi]
      have hjs : s (e,!b) = j := by simp [s, ← hj]
      have hiP : i ∈ P false := his ▸ hAp
      have hjP : j ∈ P true := hjs ▸ hBp
      have hgf : g e = false := by
        simpa [active, hi] using (mem_filter.mp hiP).2 k
      have hgt : g e = true := by
        simpa [active, hj] using (mem_filter.mp hjP).2 l
      rw [hgf] at hgt
      cases hgt
    have heY : (⟨e, heM⟩ : ↥M) ∈ Y := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h0 := hf_pure hAp
      have h1 := hf_pure hBp
      cases b <;> simp_all
    have hR : s (e,false) ∈ R := mem_image_of_mem _ heY
    cases b
    · exact (mem_sdiff.mp hAb).2 hR
    · exact (mem_sdiff.mp hBb).2 hR
  have hsep : 3 ≤ (A ∪ B)ᶜ.card := ha A B (hkeep false) (hkeep true) hdisj hnoedge
  have hsub : (A ∪ B)ᶜ ⊆ X ∪ R := by
    intro i hi
    rw [mem_compl, mem_union, not_or] at hi
    rw [mem_union]
    by_cases hflat : Flat (g ∘ active q i)
    · refine Or.inr (Classical.byContradiction fun hiR => ?_)
      have hall : ∀ k : Fin 4, g (active q i k) = g (active q i 0) := flat_eq_zero hflat
      cases hc : g (active q i 0)
      · exact hi.1 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ i, fun k => (hall k).trans hc⟩, hiR⟩)
      · exact hi.2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ i, fun k => (hall k).trans hc⟩, hiR⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ i, hflat⟩)
  have hle : (A ∪ B)ᶜ.card ≤ X.card + R.card :=
    (card_le_card hsub).trans (card_union_le X R)
  omega

#print axioms Marked.bridge_cut

end CircuitSwitch
