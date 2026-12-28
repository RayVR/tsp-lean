import SparseCuts.Block

/-!
# A bound from obstructions of any size

Fix a vertex outside the blocked set. Delete each minimal face that can block it.
For a link the new blocked set uses that face and the fixed vertex.
The cost in vertices is at most twice the size of the face.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section


open StableTrees
variable {E : Type} [Fintype E] [DecidableEq E]

variable {P Q : Finset E → Prop} {T D : Finset E} {k : ℕ} {a : E}

private theorem eliminate (hp : ClosedDown P) (ha : ¬ Blocks P D a)
    (hs : ∀ F : Finset E, F.Nonempty → ∀ W : Finset E → Prop, ClosedDown W →
      Extends P W T (insert a D ∪ F) → Fills W (k-F.card))
    (hq : ClosedDown Q) (he : Extends P Q T (insert a D))
    (hc : ∀ S, Q S → ¬ Blocks P (D ∪ S) a → Q (insert a S)) :
    Fills Q k := by
  suffices ∀ U : Finset (Finset E), (∀ S, Q S → S ∈ U) → Fills Q k from
    this univ (fun _ _ => mem_univ _)
  intro U
  induction U using Finset.strongInductionOn generalizing Q with
  | _ U ih =>
    intro hu
    by_cases hx : ∃ S, Q S ∧ a ∉ S ∧ Blocks P (D ∪ S) a
    · obtain ⟨S,hS,hx,hb⟩ := hx
      obtain ⟨F,hf,hn,hb⟩ := witness hp ha hx hb
      have hF := hq _ _ hf hS
      apply fill_face hq _ (hs F hn (link Q F) hq.link he.link)
      apply ih (U.erase F) (erase_ssubset (hu _ hF)) _ (he.delete hb)
      · intro X hX h
        refine ⟨hc X hX.1 h,fun hsub => hX.2 ?_⟩
        intro y hy
        exact (mem_insert.mp (hsub hy)).resolve_left (by rintro rfl; exact hx (hf hy))
      · intro X hX
        exact mem_erase.mpr ⟨by rintro rfl; exact hX.2 Subset.rfl,hu _ hX.1⟩
      intro X Y hs hY
      exact ⟨hq _ _ hs hY.1,fun h => hY.2 (h.trans hs)⟩
    apply fills_cone a
    exact fun S hS hn => hc S hS fun h => hx ⟨S,hS,hn,h⟩

/-- If fewer than twice the required number of vertices cannot block the set,
then each cycle of the indicated sizes bounds. -/
theorem fill_of_free (hp : ClosedDown P) (hq : ClosedDown Q) (he : Extends P Q T D)
    (h : ∀ U : Finset E, U.card + 2 ≤ 2*k → ∃ a ∈ T, ¬ Blocks P (D ∪ U) a) :
    Fills Q k := by
  induction k using Nat.strong_induction_on generalizing D Q with
  | h k ih =>
    by_cases hk : k = 0
    · exact hk.symm ▸ fills_zero Q
    obtain ⟨a,hat,ha⟩ := h ∅ (by rw [card_empty]; omega)
    rw [union_empty] at ha
    refine eliminate hp ha ?_ hq (he.grow (subset_insert _ _)) (fun S hS => he S hS a hat)
    intro F hn W hw hex
    have hpos := card_pos.mpr hn
    apply ih _ (by omega) hw hex
    intro U hu
    obtain ⟨b,hbt,hb⟩ := h (insert a F ∪ U) (by
      have := card_union_le (insert a F) U
      have := card_insert_le a F
      omega)
    exact ⟨b,hbt,fun hc => hb (hc.mono (by
      intro x hx
      simp only [mem_union,mem_insert] at hx ⊢
      tauto))⟩

#print axioms fill_of_free

end
end RailBridge.SparseCuts
