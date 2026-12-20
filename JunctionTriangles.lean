import RailJunction

/-!
# A lower bound on the cost of the four triangles

Contract each path to one vertex. Six vertices remain.
An edge in the symmetric difference must have the same label at its two ends.
A connector edge can reduce the number of labels by one at most.
-/

namespace RailJunction

open Finset RailBridge

private def path : V → Fin 6 :=
  ![0,2,3,1,2,3,1,4,5,0,4,5, 2,2,2,2,2,2, 3,3,3,3,3,3]

private theorem path_onto : Function.Surjective path := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩

private theorem same_path : ∀ s, path (segment s).1 = path (segment s).2 := by decide

private def diff (x y : Pattern) (i : Fin 12) := side x i != side y i

/-- Isolated vertices retain distinct labels. Each active pair has a single label. -/
private def label (x y : Pattern) : Fin 6 → V :=
  let d := diff x y
  if x.1 && y.1 then
    ![0, 1, 2, if d 0 then 2 else 3, 4, if d 6 then 4 else 5]
  else
    ![0, 0, if d 2 || d 0 then 0 else 2, if d 1 || d 0 then 0 else 3,
      if d 8 || d 6 then 0 else 4, if d 7 || d 6 then 0 else 5]

private def required (x y : Pattern) : ℕ := if x.1 && y.1 then 10 else 8

private theorem certificate (x y : Pattern) :
    (∀ i, diff x y i = true →
      label x y (path (triangle i).1) = label x y (path (triangle i).2)) ∧
    required x y ≤ (univ.filter fun i => diff x y i = true).card +
      2 * ((univ.image (label x y)).card - 1) := by
  revert x y
  decide +kernel

theorem triangle_count {A B S : Finset E} {x y : Pattern}
    (ha : Fits A x) (hb : Fits B y)
    (hc : Connected ends (symmDiff A B ∪ S)) :
    (if x.1 && y.1 then 10 else 8) ≤ count (symmDiff A B) S triSet := by
  obtain ⟨hl, hcost⟩ := certificate x y
  have hdiff : ∀ i, Sum.inl i ∈ symmDiff A B ↔ diff x y i = true := by
    intro i
    simp only [mem_symmDiff, ha.1, hb.1, diff]
    cases side x i <;> cases side y i <;> decide
  let g := label x y ∘ path
  have hg : (univ.image g) = univ.image (label x y) := by
    rw [show univ.image g = (univ.image path).image (label x y) from (image_image ..).symm]
    rw [image_univ_of_surjective path_onto]
  have hr := connected_rank_on (P := triSet) hc g (by
    rintro (i | ⟨s,b⟩) he
    · exact hl i ((hdiff i).mp (he.resolve_right (by simp [triSet])))
    · exact congrArg (label x y) (same_path s))
  rw [hg] at hr
  have htri : symmDiff A B ∩ triSet =
      (univ.filter fun i => diff x y i = true).image Sum.inl := by
    ext e
    cases e <;> simp [triSet, hdiff]
  unfold count
  rw [htri, card_image_of_injective _ Sum.inl_injective]
  exact hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)

#print axioms triangle_count

end RailJunction
