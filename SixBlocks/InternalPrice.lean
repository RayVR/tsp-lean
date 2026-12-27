import SixBlocks.LabelCuts

/-!
# One internal budget for six extensions

The exceptional cities of different pairs are distinct. One small
paid set cannot separate them all at less than two edges per city.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V} {Y : Type} [DecidableEq Y]
    {u : V} {c : Bool} {y : E → Bool}

theorem pair_changes (P : Finset E) (f : Bool → V → Y)
    (hf : ∀ b e, e ∈ inside g S → e ∈ color y b ∨ e ∉ P →
      f b (g e).1 = f b (g e).2) :
    let C b := inside g S ∩ changes g (f b)
    (∀ b e, e ∈ C b → e ∈ inside g S ∩ P ∧ e ∉ color y b) ∧
    (C true).card + (C false).card ≤ (inside g S ∩ P).card := by
  let C b := inside g S ∩ changes g (f b)
  have h₁ (b) (e) (he : e ∈ C b) : e ∈ inside g S ∩ P ∧ e ∉ color y b := by
    obtain ⟨hi,hh⟩ := mem_inter.mp he
    have hn := (mem_filter.mp hh).2
    exact ⟨mem_inter.mpr ⟨hi,Classical.byContradiction fun h => hn (hf b e hi (Or.inr h))⟩,
      fun h => hn (hf b e hi (Or.inl h))⟩
  have ha : (C true).card + (C false).card ≤ (inside g S ∩ P).card := by
    have hsep : Disjoint (C true) (C false) := by
      refine disjoint_left.mpr fun e ht hf => ?_
      have ht' := (h₁ _ _ ht).2
      have hf' := (h₁ _ _ hf).2
      cases he : y e <;> simp [color,he] at ht' hf'
    rw [← card_union_of_disjoint hsep]
    exact card_le_card (union_subset (fun _ he => (h₁ _ _ he).1) (fun _ he => (h₁ _ _ he).1))
  exact ⟨h₁,ha⟩

private theorem pair_count (hg : Quartic g) (hs : Separated g S)
    (hn : 6 ≤ S.card) (hv : u ∈ S) (ht : Fits g S y u c) (P : Finset E) (f : Bool → V → Y)
    (hf : ∀ b e, e ∈ inside g S → e ∈ color y b ∨ e ∉ P →
      f b (g e).1 = f b (g e).2) :
    let d := ∑ b, ((S.image (f b)).card - 1)
    6 * d ≤ (inside g S ∩ P).card - 1 ∨ (d = 1 ∧ across g S {u} ⊆ P) := by
  let C b := inside g S ∩ changes g (f b)
  obtain ⟨h₁,ha⟩ := pair_changes P f hf
  change (C true).card + (C false).card ≤ (inside g S ∩ P).card at ha
  let d b := (S.image (f b)).card - 1
  have hb (b) : (6 * d b ≤ (C b).card - 1 ∧ (0 < d b → b ≠ c → 6 * d b + 6 ≤ (C b).card)) ∨
      (b = c ∧ d b = 1 ∧ across g S {u} ⊆ P ∧ 3 ≤ (C b).card) := by
    refine (row_count hg hs ht b (f b) (fun e he h => hf b e he (Or.inl h))).imp_right ?_
    rintro ⟨hbc,hd,hsub⟩
    have hne : {u} ≠ S := fun h => by rw [← h,card_singleton] at hn;omega
    have hmin := hs.three (singleton_subset_iff.mpr hv) (singleton_nonempty _) hne
    exact ⟨hbc,hd,(fun e he => (mem_inter.mp (h₁ _ _ (hsub he)).1).2),
      hmin.trans (card_le_card hsub)⟩
  simp only [Fintype.sum_bool]
  change 6 * (d true + d false) ≤ _ ∨ (d true + d false = 1 ∧ _)
  rcases hb true with ⟨h₁,h₁'⟩|⟨h₁,hd,hu,h₃⟩ <;>
    rcases hb false with ⟨h₂,h₂'⟩|⟨h₂,hd',hu',h₄⟩
  · left
    omega
  · by_cases hz : 0 < d true
    · have := h₁' hz (by simp [← h₂])
      left
      omega
    exact Or.inr ⟨by omega,hu'⟩
  · by_cases hz : 0 < d false
    · have := h₂' hz (by simp [← h₁])
      left
      omega
    exact Or.inr ⟨by omega,hu⟩
  simp [← h₂] at h₁

private theorem small_bill (hs : Separated g S) (hn : 6 ≤ S.card)
    (P : Finset E) (u : Fin 3 → V) (hi : Function.Injective u)
    (hu : ∀ j, u j ∈ S) (T : Finset (Fin 3)) (hp : ∀ j ∈ T, across g S {u j} ⊆ P) :
    2 * T.card ≤ (inside g S ∩ P).card - 1 := by
  let U := T.image u
  have ha : U ⊆ S := image_subset_iff.mpr fun j _ => hu j
  have hcard : U.card = T.card := card_image_of_injective _ hi
  have hsub : across g S U ⊆ inside g S ∩ P := by
    intro e he
    obtain ⟨hx,hy⟩ := mem_inter.mp he
    have h := mem_border.mp hy
    refine mem_inter.mpr ⟨hx,?_⟩
    by_cases hh : (g e).1 ∈ U
    · obtain ⟨j,hj,hv⟩ := mem_image.mp hh
      refine hp j hj (mem_inter.mpr ⟨hx,mem_border.mpr ?_⟩)
      rw [hv]
      simp only [mem_singleton]
      intro he
      exact h (by rw [he.mp trivial])
    have ht : (g e).2 ∈ U := by tauto
    obtain ⟨j,hj,hv⟩ := mem_image.mp ht
    refine hp j hj (mem_inter.mpr ⟨hx,mem_border.mpr ?_⟩)
    rw [hv]
    simp only [mem_singleton]
    intro he
    exact h (by rw [he.mpr trivial])
  have ht := (card_le_univ T).trans_eq (Fintype.card_fin 3)
  have hd := card_sdiff ha
  refine le_trans ?_ (Nat.sub_le_sub_right (card_le_card hsub) 1)
  rcases hs.size ha with h|h|h|h|h <;> first | omega | (have := card_eq_zero.mpr h; omega)

/-- The six extensions use only internal edges for their repair test.
One internal edge remains available at every nonempty price level. -/
theorem internal_price (hg : Quartic g) (hs : Separated g S)
    (hn : 6 ≤ S.card)
    {p : Fin 3 → E → Bool} {a : Fin 3 → V} {z : Fin 3 → Bool}
    (hi : Function.Injective a) (ht : ∀ j, a j ∈ S ∧ Fits g S (p j) (a j) (z j))
    (P : Finset E) (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i e, e ∈ inside g S → e ∈ color (p i.1) i.2 ∨ e ∉ P →
      f i (g e).1 = f i (g e).2) :
    2 * (∑ i, ((S.image (f i)).card - 1)) ≤ (inside g S ∩ P).card - 1 := by
  let d (j : Fin 3) := ∑ b, ((S.image (f (j,b))).card - 1)
  let m := (inside g S ∩ P).card - 1
  have h (j) : 6 * d j ≤ m ∨ (d j = 1 ∧ across g S {a j} ⊆ P) :=
    pair_count hg hs hn (ht j).1 (ht j).2 P (fun b => f (j,b)) (fun b => hf (j,b))
  rw [Fintype.sum_prod_type]
  change 2 * (∑ j, d j) ≤ m
  by_cases hm : 6 ≤ m
  · have hsum := sum_le_sum (s := univ) (f := fun j => 6 * d j) (g := fun _ => m)
      (fun j _ => by dsimp only; have := h j; omega)
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hsum
    omega
  let T := univ.filter fun j => d j = 1
  have hsum : (∑ j, d j) = T.card := by
    unfold T
    rw [card_filter]
    refine sum_congr rfl fun j _ => ?_
    have := h j
    split <;> omega
  rw [hsum]
  refine small_bill hs hn P a hi (fun j => (ht j).1) T ?_
  intro j hj
  have := (mem_filter.mp hj).2
  exact ((h j).resolve_left (by omega)).2

#print axioms internal_price

end
end RailBridge.SixBlock
