import PortCuts

/-!
# Cost limit across a two-edge cut

This file gives the cost limit when two sets of ports connect across a two-edge cut.
The proof divides each set into the two cut ports and the remaining ports.
-/

namespace RailBridge.Ports

open Finset

variable {P J : Type} [DecidableEq P]
  {A : Finset P} {v t : P → P} {M : J → Finset P} {r x y : P}

/-- Remove two different ports from the cost sum. -/
private lemma cost_erase_two {S : Finset P} {w : P → ℕ} {z : P → P}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    cost S v t w z =
      (if z (v x) = z (v (t x)) then 0 else w x) +
      (if z (v y) = z (v (t y)) then 0 else w y) +
      cost ((S.erase x).erase y) v t w z := by
  unfold cost
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
  rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy', ← add_assoc]

/-- The `splice` cost agrees with the initial cost on the remaining ports. -/
private lemma cost_erase_splice {S : Finset P} {w w' : P → ℕ} {z : P → P}
    (h : ∀ p, p ≠ x → p ≠ y → w' p = w p) :
    cost ((S.erase x).erase y) v (splice t x y) w z =
      cost ((S.erase x).erase y) v t w' z := by
  unfold cost
  refine sum_congr rfl fun p hp => ?_
  have hpy : p ≠ y := (mem_erase.mp hp).1
  have hpx : p ≠ x := (mem_erase.mp (mem_erase.mp hp).2).1
  simp [splice, hpx, hpy, h p hpx hpy]

/-- The `splice` cost limits on the two sides give the cost limit on the union. -/
theorem splice_cost_le {B C : Finset P} {a b a' b' : P → ℕ} {z : P → P}
    (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) (htx : t x ∈ C) (hty : t y ∈ C)
    (hi : t (t x) = x) (hj : t (t y) = y)
    (ha : a x ≤ 2) (hb : a y ≤ 2) (hc : b (t x) = 0) (hd : b (t y) = 0)
    (hu : ∀ p, p ≠ x → p ≠ y → a' p = a p)
    (hv : ∀ p, p ≠ t x → p ≠ t y → b' p = b p)
    (hcase : (a' x = a x ∧ a' y = a y ∧ b' (t x) = 2 ∧ b' (t y) = 2) ∨
      (a x = 0 ∧ a y = 0 ∧ a' x = 0 ∧ a' y = 2 ∧ b' (t x) = 0 ∧ b' (t y) = 2))
    (h1 : 4 * ((B.image (fun p => z (v p))).card - 1) ≤ cost B v (splice t x y) a z)
    (h2 : 4 * ((C.image (fun p => z (v p))).card - 1) ≤ cost C v (splice t (t x) (t y)) b z) :
    4 * (((B ∪ C).image (fun p => z (v p))).card - 1) ≤
      cost B v t a' z + cost C v t b' z := by
  let f : P → P := fun p => z (v p)
  have htne : t x ≠ t y := fun h => hne (by rw [← hi, h, hj])
  have hB1 : cost B v (splice t x y) a z =
      (if f x = f y then 0 else a x) +
      (if f x = f y then 0 else a y) +
      cost ((B.erase x).erase y) v t a' z := by
    rw [cost_erase_two hx hy hne, cost_erase_splice hu]
    simp only [f, splice, ↓reduceIte, hne.symm, eq_comm]
  have hB2 : cost B v t a' z =
      (if f x = f (t x) then 0 else a' x) +
      (if f y = f (t y) then 0 else a' y) +
      cost ((B.erase x).erase y) v t a' z := by
    simpa only [f] using cost_erase_two (t := t) (w := a') (z := z) hx hy hne
  have hC1 : cost C v (splice t (t x) (t y)) b z =
      cost ((C.erase (t x)).erase (t y)) v t b' z := by
    rw [cost_erase_two htx hty htne, cost_erase_splice hv]
    simp [hc, hd]
  have hC2 : cost C v t b' z =
      (if f x = f (t x) then 0 else b' (t x)) +
      (if f y = f (t y) then 0 else b' (t y)) +
      cost ((C.erase (t x)).erase (t y)) v t b' z := by
    rw [cost_erase_two htx hty htne, hi, hj]
    simp only [f, eq_comm]
  have hunion : (B ∪ C).image f = B.image f ∪ C.image f := image_union B C
  have hcard : (B.image f ∪ C.image f).card + (B.image f ∩ C.image f).card =
      (B.image f).card + (C.image f).card := card_union_add_card_inter _ _
  have hBpos : 1 ≤ (B.image f).card := card_pos.mpr ⟨f x, mem_image_of_mem f hx⟩
  have hCpos : 1 ≤ (C.image f).card := card_pos.mpr ⟨f (t x), mem_image_of_mem f htx⟩
  have h1x : f x = f (t x) → 1 ≤ (B.image f ∩ C.image f).card := fun h =>
    card_pos.mpr ⟨f x, mem_inter.mpr ⟨mem_image_of_mem f hx, h ▸ mem_image_of_mem f htx⟩⟩
  have h1y : f y = f (t y) → 1 ≤ (B.image f ∩ C.image f).card := fun h =>
    card_pos.mpr ⟨f y, mem_inter.mpr ⟨mem_image_of_mem f hy, h ▸ mem_image_of_mem f hty⟩⟩
  have h2xy : f x = f (t x) → f y = f (t y) → f x ≠ f y →
      2 ≤ (B.image f ∩ C.image f).card := by
    intro hfx hfy hne_f
    have hsub : ({f x, f y} : Finset P) ⊆ B.image f ∩ C.image f := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact mem_inter.mpr ⟨mem_image_of_mem f hx, hfx ▸ mem_image_of_mem f htx⟩
      · exact mem_inter.mpr ⟨mem_image_of_mem f hy, hfy ▸ mem_image_of_mem f hty⟩
    exact (card_pair hne_f) ▸ card_le_card hsub
  change 4 * (((B ∪ C).image f).card - 1) ≤ cost B v t a' z + cost C v t b' z
  rw [hunion, hB2, hC2]
  rw [hB1] at h1
  rw [hC1] at h2
  change 4 * ((B.image f).card - 1) ≤ _ at h1
  change 4 * ((C.image f).card - 1) ≤ _ at h2
  split_ifs at h1 ⊢
  all_goals
    try have := h1x ‹_›
    try have := h1y ‹_›
    try have := h2xy ‹_› ‹_› ‹_›
    rcases hcase with ⟨_, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> omega

#print axioms splice_cost_le

end RailBridge.Ports
