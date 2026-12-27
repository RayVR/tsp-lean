import FactorSwaps.ColorPairs

/-!
# Common component labels on a set of vertices

Each vertex has six labels, one for each pair of colors.
Each group pays for the distinct labels in each row.
A merge saves one unit for each row with a common label in different groups.
-/

namespace RailBridge.FactorSwap
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {L : Finset V} {l : Duo → V → Finset V}
    {f : V → Finset V} {R : Finset (Finset V)} {t : ℕ}

def labelCount (L : Finset V) (l : Duo → V → Finset V) (f : V → Finset V) : ℕ :=
  ∑ i, (L.image fun v => (f v,l i v)).card

def sharedRows (L : Finset V) (l : Duo → V → Finset V) (f : V → Finset V)
    (R : Finset (Finset V)) : Finset Duo :=
  univ.filter fun i => ∃ u ∈ L, ∃ v ∈ L,
    f u ∈ R ∧ f v ∈ R ∧ f u ≠ f v ∧ l i u = l i v

/-- No merge saves t/2 labels for each group it removes. -/
def Separated (L : Finset V) (l : Duo → V → Finset V) (t : ℕ)
    (f : V → Finset V) : Prop :=
  ∀ R ⊆ L.image f, 1 < R.card → 2 * (sharedRows L l f R).card < t * (R.card - 1)

private theorem merge_count (h : R ⊆ L.image f) {b : Finset V} (hb : b ∈ R) :
    (L.image fun v => if f v ∈ R then b else f v).card + (R.card - 1) =
      (L.image f).card := by
  have he : (L.image fun v => if f v ∈ R then b else f v) = insert b (L.image f \ R) := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      split
      · exact mem_insert_self _ _
      next hn => exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_image_of_mem f hv,hn⟩)
    intro ha
    rcases mem_insert.mp ha with rfl|ha
    · obtain ⟨v,hv,hv'⟩ := mem_image.mp (h hb)
      exact mem_image.mpr ⟨v,hv,by simp [hv',hb]⟩
    obtain ⟨hi,hn⟩ := mem_sdiff.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨v,hv,if_neg hn⟩
  rw [he,card_insert_of_not_mem (by simp [hb])]
  have := card_sdiff_add_card_eq_card h
  have := card_pos.mpr ⟨b,hb⟩
  omega

private theorem merge_bill (L : Finset V) (l : Duo → V → Finset V)
    (f : V → Finset V) (R : Finset (Finset V)) (b : Finset V) :
    labelCount L l (fun v => if f v ∈ R then b else f v) +
      (sharedRows L l f R).card ≤ labelCount L l f := by
  unfold labelCount
  rw [show (sharedRows L l f R).card =
      ∑ i, if i ∈ sharedRows L l f R then 1 else 0 by rw [← card_filter,filter_mem_eq_inter,univ_inter],
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let S := L.image fun v => (f v,l i v)
  let π (p : Finset V × Finset V) := (if p.1 ∈ R then b else p.1,p.2)
  have he : (L.image fun v => (if f v ∈ R then b else f v,l i v)) = S.image π := by
    unfold S
    rw [image_image]
    rfl
  rw [he]
  have hle : (S.image π).card ≤ S.card := card_image_le
  split
  next hi =>
    change (S.image π).card + 1 ≤ S.card
    apply Nat.lt_of_le_of_ne hle
    intro heq
    have hinj := card_image_iff.mp heq
    obtain ⟨u,hu,v,hv,h₁,h₂,h₃,h₄⟩ := (mem_filter.mp hi).2
    have hx : (f u,l i u) ∈ S := mem_image_of_mem (fun w => (f w,l i w)) hu
    have hy : (f v,l i v) ∈ S := mem_image_of_mem (fun w => (f w,l i w)) hv
    exact h₃ (congrArg Prod.fst (hinj hx hy (by simp [π,h₁,h₂,h₄])))
  exact hle

/-- Merge groups until each remaining family has too few common labels. -/
theorem separate (L : Finset V) (l : Duo → V → Finset V) (t : ℕ) (f : V → Finset V) :
    ∃ y : V → Finset V, Separated L l t y ∧
      2 * labelCount L l y + t * (L.image f).card ≤
      2 * labelCount L l f + t * (L.image y).card := by
  generalize he : (L.image f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases h : Separated L l t f
    · exact ⟨f,h,by rw [he]⟩
    unfold Separated at h
    push_neg at h
    obtain ⟨R,hr,hs,ht⟩ := h
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < R.card by omega)
    let z (v) := if f v ∈ R then b else f v
    have hc : (L.image z).card + (R.card - 1) = n := (merge_count hr hb).trans he
    have hu := congrArg (t * ·) hc
    dsimp only at hu
    rw [mul_add] at hu
    obtain ⟨y,hy,hm⟩ := ih _ (show (L.image z).card < n by omega) z rfl
    have hd : labelCount L l z + (sharedRows L l f R).card ≤ labelCount L l f :=
      merge_bill L l f R b
    exact ⟨y,hy,by omega⟩


end
end RailBridge.FactorSwap
