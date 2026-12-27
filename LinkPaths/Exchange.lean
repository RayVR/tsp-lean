import DisjointCompletions

/-!
# Exchange between two connected color classes

Specify which edges of the first class change to the second.
Some edges of the second class can change to the first.
Leave all other classes intact.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E I J : Type} [DecidableEq E] [DecidableEq I]
    {g : E → V × V} {D : Finset E} {p q : E → I} {a b : I}

/-- The set D omits the edges held in reserve. No cut bound is
necessary for this exchange. -/
theorem exchange [Fintype E] (hp : ∀ i, Connected g (D.filter fun e => p e = i))
    (hab : a ≠ b) (M : Finset E) :
    ∃ q : E → I, (∀ i, Connected g (D.filter fun e => q e = i)) ∧
    (∀ e, p e = a → q e = if e ∈ M then b else a) ∧
    (∀ e, p e = b → q e = a ∨ q e = b) ∧
    (∀ e, p e ≠ a → p e ≠ b → q e = p e) := by
  let A := D.filter fun e => p e = a
  let B := D.filter fun e => p e = b
  have ha : Connected g ((A \ M) ∪ (A ∩ M)) := by
    convert hp a using 1
    ext
    simp only [mem_union,mem_sdiff,mem_inter,A]
    tauto
  obtain ⟨Y,hY,h₁,h₂⟩ := disjoint_completions _ _ B ha
    (connected_mono (hp b) subset_union_right) (connected_mono (hp b) subset_union_right)
    (fun d hd => ⟨d,by rw [insert_erase hd]; exact hp b⟩)
  let q e := if p e = a then (if e ∈ M then b else a)
    else if e ∈ Y then a else p e
  have hz {e} (he : p e ≠ b) : e ∉ Y := fun h => he (mem_filter.mp (hY h)).2
  have eq (e) (h : p e ≠ a) (h' : p e ≠ b) : q e = p e := by simp [q,h,hz h']
  refine ⟨q,?_,fun e h => by simp [q,h],fun e h => ?_,eq⟩
  · intro i
    rcases eq_or_ne i a with rfl|hi
    · apply connected_mono h₁
      intro e he
      rcases mem_union.mp he with he|he
      · obtain ⟨he,hn⟩ := mem_sdiff.mp he
        obtain ⟨hd,h⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hd,by simp [q,h,hn]⟩
      obtain ⟨hd,h⟩ := mem_filter.mp (hY he)
      exact mem_filter.mpr ⟨hd,by simp [q,h,hab.symm,he]⟩
    rcases eq_or_ne i b with rfl|hj
    · apply connected_mono h₂
      intro e he
      rcases mem_union.mp he with he|he
      · obtain ⟨he,hm⟩ := mem_inter.mp he
        obtain ⟨hd,h⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hd,by simp [q,h,hm]⟩
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      obtain ⟨hd,h⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hd,by simp [q,h,hab.symm,hn]⟩
    apply connected_mono (hp i)
    intro e he
    obtain ⟨hd,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hd,(eq e (h.trans_ne hi) (h.trans_ne hj)).trans h⟩
  by_cases he : e ∈ Y <;> simp [q,h,hab.symm,he]

#print axioms exchange

end
end RailBridge.Precolor
