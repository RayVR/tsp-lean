import CommonCredit

/-!
# One comparison edge in the tree construction

Omit the comparison edge from the minimum tree if possible.
The new repair can then avoid the edge whenever the original
repair avoids it.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E W : Type} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]
    [Nonempty W] {G : E → W × W} {w : E → ℝ} {x : E → Bool} {H : Finset E}

omit [Fintype W] [DecidableEq W] [Nonempty W] in
private theorem tree_without (hall : Connected G univ) (w : E → ℝ) (f : E) :
    ∃ F, Connected G F ∧ fee G w ∅ = ∑ e ∈ F, w e ∧
      (f ∈ F → ∀ A, Connected G A → fee G w ∅ = ∑ e ∈ A, w e → f ∈ A) := by
  by_cases ha : ∃ A, Connected G A ∧ fee G w ∅ = ∑ e ∈ A, w e ∧ f ∉ A
  · obtain ⟨F,hF,hc,hn⟩ := ha
    exact ⟨F,hF,hc,fun h => (hn h).elim⟩
  obtain ⟨F,hF,hc⟩ := fee_attained (X := ∅) (w := w) hall
  exact ⟨F,by simpa using hF,hc,fun _ A hA he => by_contra fun hn => ha ⟨A,hA,he,hn⟩⟩

/-- A single tree works for all colorings and all their cheapest
repairs. The new repair uses f only if the old one uses f. -/
theorem comparison_tree (hall : Connected G univ) (hw : ∀ d, 0 ≤ w d) (f : E) :
    ∃ F, Connected G F ∧ fee G w ∅ = ∑ e ∈ F, w e ∧
      ∀ (x : E → Bool) (H : Finset E), (∀ b, Connected G (color x b ∪ H)) →
      (∀ D, (∀ b, Connected G (color x b ∪ D)) →
        (∑ e ∈ H, w e) ≤ ∑ e ∈ D, w e) →
      ∃ R ⊆ F, (f ∈ R → f ∈ H) ∧ (∀ b, Connected G (color x b ∪ R)) ∧
        ∀ D, (∀ b, Connected G (color x b ∪ D)) →
          (∑ e ∈ R, w e) ≤ ∑ e ∈ D, w e := by
  obtain ⟨F,hF,hc,hf⟩ := tree_without hall w f
  refine ⟨F,hF,hc,?_⟩
  intro x H h hm
  obtain ⟨R,hr,ha,ht⟩ := divide_connection hall h hF
  have hs := sum_sdiff hr (f := w)
  have hl := fee_le (w := w) hall (show Connected G (∅ ∪ (H ∪ (F \ R))) by simpa)
  have hu : (∑ e ∈ H ∪ (F \ R), w e) ≤ (∑ e ∈ H, w e) + ∑ e ∈ F \ R, w e :=
    (le_add_of_nonneg_right (sum_nonneg fun d _ => hw d)).trans_eq sum_union_inter
  have he : fee G w ∅ = ∑ e ∈ H ∪ (F \ R), w e := by
    exact le_antisymm hl (by linarith only [hc,hu,hs,hm R ha])
  refine ⟨R,hr,fun h' => ?_,ha,fun D hD => ?_⟩
  · exact (mem_union.mp (hf (hr h') _ ht he)).resolve_right
      (fun hh => (mem_sdiff.mp hh).2 h')
  linarith only [hu,he,hc,hs,hm D hD]

#print axioms comparison_tree

end
end RailBridge.Paired
