import EvenThirds
import ThirdConnection

/-!
# Three completions on a bridgeless graph

Fix an edge set A that meets each cut of size two. Select an even set S.
Connect A first. A second tree connects A union S.
The second tree also serves S and its symmetric difference with A.
Those two sets need opposite parts of A.
-/

namespace RailBridge.Pairs

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {w : E → ℝ} {A S : Finset E}
open scoped symmDiff

omit [Fintype V] [DecidableEq V] in
private theorem add_edges (ha : Connected g univ) (hw : ∀ e, 0 ≤ w e)
    (X Y : Finset E) : fee g w X ≤ (∑ e ∈ Y, w e) + fee g w (X ∪ Y) := by
  obtain ⟨F,hF,hc⟩ := fee_attained (X := X ∪ Y) (w := w) ha
  rw [union_assoc] at hF
  rw [hc]
  apply (fee_le ha hF).trans
  exact (le_add_of_nonneg_right (sum_nonneg (s := Y ∩ F) fun e _ => hw e)).trans_eq
    sum_union_inter

omit [Fintype V] [DecidableEq V] in
theorem share_connection (ha : Connected g univ) (hw : ∀ e, 0 ≤ w e) (A S : Finset E) :
    fee g w S + fee g w (S ∆ A) ≤ (∑ e ∈ A, w e) + 2 * fee g w (A ∪ S) := by
  have h₀ : S ∪ (A \ S) = A ∪ S := by ext; simp; tauto
  have h₁ : (S ∆ A) ∪ (A ∩ S) = A ∪ S := by ext; simp [symmDiff_def]; tauto
  have ht := add_le_add (add_edges ha hw S (A \ S)) (add_edges ha hw (S ∆ A) (A ∩ S))
  rw [h₀,h₁,add_add_add_comm,← two_mul] at ht
  have hh := sum_sdiff (f := w) (inter_subset_left (s₁ := A) (s₂ := S))
  rw [sdiff_inter_self_left] at hh
  rwa [hh] at ht

variable [Nonempty V]

/-- Contract the edges of A. Only the other edges enter the bound. -/
theorem fee_outside (hw : ∀ e, 0 ≤ w e) (A : Finset E) (k : ℕ) (hk : 1 ≤ k)
    (hcut : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      (∀ e ∈ A, f (g e).1 = f (g e).2) →
      k ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) :
    fee g w A ≤ (2 - 2 / (Fintype.card V : ℝ)) / k * ∑ e, if e ∈ A then 0 else w e := by
  let c (e) := if e ∈ A then 0 else w e
  obtain ⟨T,hT,ht⟩ := cheap_connection g k hk A hcut c
    (fun e => by unfold c; split; exacts [le_rfl,hw _])
  have hc : Connected g (A ∪ (T \ A)) := by
    apply connected_mono hT
    intro e he
    simp at he ⊢
    tauto
  refine (fee_le (connected_mono hT (subset_univ _)) hc).trans ?_
  rw [sdiff_eq_filter,sum_filter]
  simpa only [c,ite_not] using ht

/-- The estimate holds for every A that meets all cuts of size two.
The set A need not be even. -/
theorem three_fees (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h2 : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      2 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (ha : ∀ f : V → Bool, (∃ a b, f a ≠ f b) →
      (∀ e ∈ A, f (g e).1 = f (g e).2) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card)
    (hw : ∀ e, 0 ≤ w e) :
    ∃ S, EvenState g S ∧ fee g w A + fee g w S + fee g w (S ∆ A) ≤
      (∑ e ∈ A, w e) + (1 - 1 / (Fintype.card V : ℝ)) * ∑ e, if e ∈ A then 0 else w e := by
  let c (e) := if e ∈ A then 0 else w e
  obtain ⟨S,he,hc,hs⟩ := heavy_even hl h2 c
  have h4 (f : V → Bool) (hn : ∃ a b, f a ≠ f b)
      (h : ∀ e ∈ A ∪ S, f (g e).1 = f (g e).2) :
      4 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card := by
    have h₀ := ha f hn fun e h' => h e (mem_union_left _ h')
    have h₁ := hs f fun e h' => h e (mem_union_right _ h')
    omega
  have hall : Connected g univ := by
    intro f hf a b
    by_contra hn
    have hh := h2 f ⟨a,b,hn⟩
    simp [fun e => hf e (mem_univ _)] at hh
  have hm (e) : (if e ∈ S then 0 else c e) = if e ∈ A ∪ S then 0 else w e := by
    by_cases he : e ∈ S <;> simp [he,c]
  simp only [hm] at hc
  have hk : 0 ≤ 1 - 1 / (Fintype.card V : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast (Fintype.card_pos (α := V))) |>.trans (by norm_num))
  have hle := mul_le_mul_of_nonneg_left hc hk
  have p := fee_outside hw A 3 (by decide) ha
  have q := fee_outside hw (A ∪ S) 4 (by decide) h4
  push_cast at p q
  unfold c at hle
  refine ⟨S,he,?_⟩
  have coeff : 2 - 2 / (Fintype.card V : ℝ) = 2 * (1 - 1 / (Fintype.card V : ℝ)) := by ring
  rw [coeff] at p q
  linarith only [p,q,hle,share_connection hall hw A S]

#print axioms share_connection
#print axioms fee_outside
#print axioms three_fees

end
end RailBridge.Pairs
