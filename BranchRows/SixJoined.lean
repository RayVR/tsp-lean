import BranchRows.SixLocal
import BranchRows.SixAway

/-!
# Both colors stay connected after one vertex deletion
-/

namespace RailBridge.Branch.Generic
open Finset Paired Uniform
open scoped Classical
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

/-- Add the repairs on the base to the edges marked in the blocks. -/
def allFix (R : B → TableInk (FourBits × Fin 3)) (r : B)
    (H : EvenColors (baseSix a) → Finset E) (i : Sample a) :=
  localFix R r i ∪ (H i.1).image Sum.inr

private theorem flip_color {x c b : Bool} (h : x = (c ^^ b)) :
    (x ^^ b) = c := by
  rw [h]
  simp

variable {R : B → TableInk (FourBits × Fin 3)} {r : B} {s : Fin 4}
    {p : B → Hub → Fin 4 → ℝ}

theorem paint_away (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (h : ∀ b, BlockLaw sixLayout (R b) (if b = r then some (false, 0) else none) s (p b))
    {H : EvenColors (baseSix a) → Finset E}
    (ha : ∀ x c, Away (baseSix a) r (color x.val c ∪ H x))
    (i : Sample a) (c : Bool) :
    Away (graphSix a) (r,false,0) (color (paint R i) c ∪ allFix R r H i) := by
  have cell (b : B) (j : Cell)
      (hx : (R b).bit (choiceAt i b) j = (c ^^ flipAt i b) ∨
        (R b).fix (choiceAt i b) j = true) :
      Sum.inl (b,j) ∈ color (paint R i) c ∪ allFix R r H i := by
    rcases hx with he|hf
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,flip_color he⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hf⟩))
  apply graphSix_away hd
  · intro f hf
    apply ha i.1 c f
    intro e he
    refine hf e (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rcases mem_union.mp he with hcol|hfix
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hcol).2⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hfix))
  · intro b hb f hf
    exact (h b).through (if_neg hb) (choiceAt i b) (c ^^ flipAt i b) f
      (fun j hj => hf j (cell b j hj))
  · intro f out hf hl
    apply (h r).outside (false,0) (if_pos rfl) (choiceAt i r) (c ^^ flipAt i r) f out
    · exact fun j h1 h2 hj => hf j h1 h2 (cell r j hj)
    intro v hv hx
    apply hl v hv
    rcases hx with he|hf
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      exact (lead_color hd i r v).trans (flip_color he)
    · exact mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,v,rfl,hf⟩))

#print axioms paint_away

end
end RailBridge.Branch.Generic
