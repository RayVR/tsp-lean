import CapSharedRank

/-!
# Sum of the four deficits when each word has an exclusive label

A label can add a component to the partition on shared labels only
when its selected sides miss both neighbors.
-/

namespace RailBridge.CapWord

open Finset

noncomputable section

local notation "𝔽" => ZMod 2

variable {V I J : Type} [DecidableEq V] [Fintype I] [Fintype J]
    {U : Word I V} {W : Word J V} {K : Finset V} {i : I} {j : J}
    {x : I → Bool} {y : J → Bool} {u v : V} {g : Bool → Bool → V → V}

private theorem add_label (hU : Side U K i) {f : V → V} {b : Bool}
    (hf : ∀ a, x a = b → f (U.pos a) = f (U.pos (U.next a)))
    {S : Finset V} (hS : K.image f ⊆ S) :
    (insert (f (U.pos i)) S).card ≤ S.card + miss U x i b := by
  unfold miss
  split
  · rename_i h
    suffices hp : f (U.pos i) ∈ S by rw [insert_eq_of_mem hp,Nat.add_zero]
    apply hS
    rcases h with h | h
    · rw [hf i h]
      exact mem_image_of_mem _ hU.after
    have he := hf _ h
    rw [Equiv.apply_symm_apply] at he
    rw [← he]
    exact mem_image_of_mem _ hU.before
  exact card_insert_le _ _

variable [Fintype V]

private theorem add_two (hU : Side U K i) (hW : Side W K j)
    (hall : ∀ w, w ∈ K ∨ w = U.pos i ∨ w = W.pos j)
    (hg : Respects U W x y g) (b c : Bool) :
    deficit (g b c) ≤ shared K (g b c) + miss U x i b + miss W y j c := by
  let f := g b c
  have hs : univ.image f ⊆ insert (f (W.pos j)) (insert (f (U.pos i)) (K.image f)) := by
    intro a ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    rcases hall w with hw | rfl | rfl
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hw))
    · simp
    simp
  have h₁ := add_label hU (hg b c).1 (Subset.refl _)
  have h₂ := add_label hW (hg b c).2 (subset_insert _ _ : K.image f ⊆ insert (f (U.pos i)) _)
  have h₃ := card_le_card hs
  unfold deficit shared
  unfold f at *
  omega

/-- One pointwise estimate includes all cases of one to three shared labels. -/
theorem exclusive_budget (hU : Side U K i) (hW : Side W K j)
    (hne : U.pos i ≠ W.pos j) (hall : ∀ w, w ∈ K ∨ w = U.pos i ∨ w = W.pos j)
    (hu : Opposite U K u) (hv : Opposite W K v)
    (hb : ∀ p, boundary U x p = boundary W y p) (hg : Respects U W x y g) :
    2 * (∑ b, ∑ c, deficit (g b c)) +
      4 * ((if Change U x i then 1 else 0) + (if Change W y j then 1 else 0)) +
      4 * (marks U K x).card + 3 * gain K (marks U K x) u v ≤ 8 * K.card := by
  have he (b c) := marked_partition hU hW hne hb (hg b c).1
  have hs := shared_bound hu hv hU.card_le (marks_sub U K x) hg he
  have h₁ := add_two hU hW hall hg true true
  have h₂ := add_two hU hW hall hg true false
  have h₃ := add_two hU hW hall hg false true
  have h₄ := add_two hU hW hall hg false false
  have hm := misses U x i
  have hn := misses W y j
  have hk := card_pos.mpr hU.nonempty
  simp only [Fintype.sum_bool] at hs ⊢
  omega

#print axioms exclusive_budget

end
end RailBridge.CapWord
