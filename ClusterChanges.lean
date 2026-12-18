import AlternatingCaps

/-!
# Cuts of two rows of labels

A triangle contributes zero or two edges to each cut.
One divided triangle must have a second triangle or two changes on the other row.
-/

namespace RailBridge

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem changes_two (P : Equiv.Perm X) (f : X → Bool)
    (h : ∃ i, f i ≠ f (P i)) :
    2 ≤ (univ.filter fun i => f i ≠ f (P i)).card := by
  have hr := RailMixture.transition_two P f h
  rw [sum_boole] at hr
  exact_mod_cast hr

theorem cluster_changes (R P : Equiv.Perm X) (h2 : ∀ i, P (P i) ≠ i)
    (hsame : ∀ f : X → Bool, (∀ i, f i = f (R i)) → ∀ i, f i = f (P (P i)))
    (hconn : ∀ f : X → Bool, (∀ i, f i = f (R i)) →
      (∀ i, f i = f (P i)) → ∀ i j, f i = f j)
    (a b : X → Bool)
    (hne : ¬ (∀ i j, a i = a j) ∨ ∃ i, a i ≠ b i) :
    4 ≤ 2 * (univ.filter fun i => a i ≠ a (R i) ∨ a i ≠ b i).card +
      (univ.filter fun i => b i ≠ b (P i)).card := by
  let A := univ.filter fun i => a i ≠ a (R i) ∨ a i ≠ b i
  let B := univ.filter fun i => b i ≠ b (P i)
  change 4 ≤ 2 * A.card + B.card
  by_cases hR : ∀ i, a i = a (R i)
  case neg =>
    push_neg at hR
    have h : 2 ≤ A.card := (changes_two R a hR).trans
      (card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp h).2⟩)
    omega
  have ha := hsame a hR
  by_cases h : ∃ i, a i ≠ b i
  · obtain ⟨i, hi⟩ := h
    have hi' : i ∈ A := mem_filter.mpr ⟨mem_univ _, Or.inr hi⟩
    by_cases hP : ∀ i, b i = b (P i)
    · have hp : P (P i) ∈ A := by
        refine mem_filter.mpr ⟨mem_univ _, Or.inr ?_⟩
        rw [← ha i, ← hP (P i), ← hP i]
        exact hi
      have htwo : 2 ≤ A.card := by
        rw [← card_pair (h2 i)]
        exact card_le_card (insert_subset hp (singleton_subset_iff.mpr hi'))
      omega
    · push_neg at hP
      have hpos := card_pos.mpr (show A.Nonempty from ⟨i, hi'⟩)
      have htwo : 2 ≤ B.card := changes_two P b hP
      omega
  push_neg at h
  have he : a = b := funext h
  subst b
  have hp : ¬ ∀ i, a i = a (P i) := by
    intro hp
    rcases hne with hn | ⟨i, hi⟩
    · exact hn (hconn a hR hp)
    · exact hi rfl
  push_neg at hp
  obtain ⟨i, hi⟩ := hp
  apply le_add_left
  refine four_changes P h2 a ha B ?_ i (mem_filter.mpr ⟨mem_univ _, hi⟩) hi
  intro j
  simp only [B, mem_filter, mem_univ, true_and, ← ha j, ne_comm]

#print axioms cluster_changes

end RailBridge
