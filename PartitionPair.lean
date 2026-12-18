import PartitionCharge
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Two blocks of labels

An edge between two blocks has different colors at its ends in each nonconstant partition.
Thus two partitions with disjoint cuts include a constant partition.
-/

namespace RailBridge

open Finset

/-- A nonconstant partition that respects `T` has at most one block for each two edges of `Tᶜ`. -/
theorem blocks_left {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (ends : E → I × I) (T : Finset E)
    (h4 : ∀ g : I → Bool, (∃ i j, g i ≠ g j) →
      4 ≤ (univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card)
    (f : I → I) (hf : ∀ e ∈ T, f (ends e).1 = f (ends e).2) :
    (univ.image f).card ≤ 1 ∨ 2 * (univ.image f).card ≤ Tᶜ.card := by
  by_cases h : (univ.image f).card ≤ 1
  · exact Or.inl h
  right
  have hbound := partition_edges ends f 4 (fun _ => 0) (by
    intro j hj hn
    obtain ⟨a, _, rfl⟩ := mem_image.mp hj
    obtain ⟨b, hb⟩ := hn
    exact le_trans (h4 (fun i => decide (f i = f a)) ⟨b, a, by simp [hb]⟩)
      (Nat.le_add_right _ _)) (lt_of_not_ge h)
  have hs : (univ.filter fun e => f (ends e).1 ≠ f (ends e).2) ⊆ Tᶜ := by
    intro e he
    exact mem_compl.mpr fun h => (mem_filter.mp he).2 (hf e h)
  have hc := card_le_card hs
  simp only [sum_const_zero, add_zero] at hbound
  omega

variable {I E : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype E]

theorem two_blocks (ends : E → I × I) (T : Finset E)
    (h4 : ∀ g : I → Bool, (∃ i j, g i ≠ g j) →
      4 ≤ (univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card)
    (ht : ∀ f : I → I,
      (∀ e ∈ T, f (ends e).1 = f (ends e).2) → (univ.image f).card ≤ 2)
    (f g : I → I)
    (hf : ∀ e ∈ T, f (ends e).1 = f (ends e).2)
    (hg : ∀ e ∈ T, g (ends e).1 = g (ends e).2)
    (hfg : ∀ e, f (ends e).1 = f (ends e).2 ∨ g (ends e).1 = g (ends e).2) :
    4 * density ends f ≤ 1 ∧ 4 * density ends g ≤ 1 ∧
      (density ends f = 0 ∨ density ends g = 0) := by
  let B (u : I → I) := univ.filter fun e => u (ends e).1 ≠ u (ends e).2
  have hlarge (u : I → I) (hne : density ends u ≠ 0) : 4 ≤ (B u).card := by
    have hcard : 1 < (univ.image u).card := by
      by_contra! hc
      exact hne (by simp [density, Nat.sub_eq_zero_of_le hc])
    obtain ⟨_, hx, _, hy, hxy⟩ := one_lt_card.mp hcard
    obtain ⟨x, _, rfl⟩ := mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    let c := fun i => decide (u i = u y)
    apply le_trans (h4 c ⟨x, y, by simp [c, hxy]⟩)
    apply card_le_card
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, fun heq => (mem_filter.mp he).2 (by simp [c, heq])⟩
  have hbound (u : I → I) (hu : (univ.image u).card ≤ 2) :
      4 * density ends u ≤ 1 := by
    by_cases h : density ends u = 0
    · simp [h]
    have hx := hlarge u h
    have hp : 0 < ((B u).card : ℝ) := by exact_mod_cast (show 0 < (B u).card by omega)
    rw [density, ← mul_div_assoc, div_le_iff₀ hp, one_mul]
    have ha : 4 * ((univ.image u).card - 1) ≤ (B u).card := by omega
    exact_mod_cast ha
  refine ⟨hbound f (ht f hf), hbound g (ht g hg), ?_⟩
  by_contra! hn
  obtain ⟨e, he⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (hlarge f hn.1))
  let i := (ends e).1
  let j := (ends e).2
  have hij : f i ≠ f j := (mem_filter.mp he).2
  have heq : g i = g j := (hfg e).resolve_left hij
  obtain ⟨d, hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (hlarge g hn.2))
  have hk : ∃ k, g i ≠ g k := by
    by_contra! h
    exact (mem_filter.mp hd).2 ((h _).symm.trans (h _))
  obtain ⟨k, hk⟩ := hk
  let p := fun x => (f x, g x)
  let q := Function.invFun p ∘ p
  have hinv (x : I) : p (q x) = p x := Function.invFun_eq ⟨x, rfl⟩
  have hsep (x y : I) (h : q x = q y) : f x = f y ∧ g x = g y :=
    Prod.mk.inj ((hinv x).symm.trans ((congrArg p h).trans (hinv y)))
  have hq := ht q (fun e he => congrArg (Function.invFun p) (Prod.ext (hf e he) (hg e he)))
  exact (not_lt_of_ge hq) (two_lt_card.mpr
    ⟨q i, mem_image_of_mem _ (mem_univ _), q j, mem_image_of_mem _ (mem_univ _),
      q k, mem_image_of_mem _ (mem_univ _), fun h => hij (hsep i j h).1,
      fun h => hk (hsep i k h).2, fun h => hk (heq.trans (hsep j k h).2)⟩)

#print axioms blocks_left
#print axioms two_blocks

end RailBridge
