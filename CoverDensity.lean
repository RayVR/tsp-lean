import AnchorRank
import PartitionCharge

/-!
# Rank bound from edge covers

Each vertex is an end of an edge in `D` with two different ends.
Each label map that is constant on `X` gives the same label to the two ends of each edge in `D`.
A minimum cut bound on partitions then gives a rank bound on the edges in `univ \ D`.
-/

namespace RailBridge
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable [Nonempty V] {E : Type} [DecidableEq E] [Fintype E]

/-- An edge cover `D` with a minimum cut bound gives a rank bound on `univ \ D`. -/
theorem covered_anchors (g : E → V × V) (a : E → V) (D : Finset E)
    (hs : 3 ≤ (univ \ D).card)
    (hx : ∀ v, ∃ e ∈ D, ((g e).1 = v ∨ (g e).2 = v) ∧ (g e).1 ≠ (g e).2)
    (hc : ∀ b : V → Bool, 2 ≤ (univ.filter fun v => b v = true).card →
      2 ≤ (univ.filter fun v => b v = false).card →
      6 ≤ (univ.filter fun e => b (g e).1 ≠ b (g e).2).card)
    (X : Finset (V × V)) (hd : D.image g ⊆ X)
    (f : Finset E → V → V)
    (hf : ∀ T ∈ (univ \ D).powerset, ∀ e ∈ X, f T e.1 = f T e.2)
    (ha : ∀ T ∈ (univ \ D).powerset, ∀ e ∈ univ \ D, f T (a e) =
      f T (if e ∈ T then (g e).1 else (g e).2)) :
    (∑ T ∈ (univ \ D).powerset, (((univ.image (f T)).card - 1 : ℕ) : ℝ)) ≤
      2 ^ ((univ \ D).card - 3) * fee id (fun _ => 1) X := by
  have hdens : ∀ l : V → V, (∀ p ∈ X, l p.1 = l p.2) →
      (3 : ℝ) * ((((univ.image l).card - 1 : ℕ) : ℝ) - 0) ≤
        (((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card : ℝ) := by
    intro l hl
    by_cases hm : (univ.image l).card ≤ 1
    · have hz : (univ.image l).card - 1 = 0 := Nat.sub_eq_zero_of_le hm
      simp [hz]
    have hD : ∀ e ∈ D, l (g e).1 = l (g e).2 := fun e he =>
      hl (g e) (hd (mem_image_of_mem g he))
    have hside (j : V) (c : Bool) (v : V) (hv : decide (l v = j) = c) :
        2 ≤ (univ.filter fun x => decide (l x = j) = c).card := by
      obtain ⟨e, heD, hve, hne⟩ := hx v
      obtain ⟨u, huv, hlu⟩ : ∃ u, u ≠ v ∧ l u = l v := by
        rcases hve with h1 | h2
        · exact ⟨(g e).2, h1 ▸ hne.symm, by rw [← h1, hD e heD]⟩
        · exact ⟨(g e).1, h2 ▸ hne, by rw [← h2, hD e heD]⟩
      have hsub : ({u, v} : Finset V) ⊆ univ.filter fun x => decide (l x = j) = c := by
        intro x hx'
        simp only [mem_insert, mem_singleton] at hx'
        simp only [mem_filter, mem_univ, true_and]
        rcases hx' with rfl | rfl
        · simpa [hlu] using hv
        · exact hv
      exact (card_pair huv).symm.trans_le (card_le_card hsub)
    have hcut : ∀ j ∈ univ.image l, (∃ i, l i ≠ j) →
        6 ≤ (univ.filter fun e =>
          decide (l (g e).1 = j) ≠ decide (l (g e).2 = j)).card +
          ∑ i ∈ univ.filter (fun i => l i = j), 0 := by
      intro j hj ⟨w, hw⟩
      obtain ⟨v, _, hv⟩ := mem_image.mp hj
      simp only [sum_const_zero, add_zero]
      exact hc (fun x => decide (l x = j))
        (hside j true v (by simp [hv]))
        (hside j false w (by simp [hw]))
    have hpart := partition_edges g l 6 (fun _ => 0) hcut (lt_of_not_ge hm)
    simp only [sum_const_zero, add_zero] at hpart
    have hfilt : (univ.filter fun e => l (g e).1 ≠ l (g e).2) =
        (univ \ D).filter fun e => l (g e).1 ≠ l (g e).2 := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      exact ⟨fun hne => ⟨fun heD => hne (hD e heD), hne⟩, fun ⟨_, hne⟩ => hne⟩
    rw [hfilt] at hpart
    have hnat : 3 * ((univ.image l).card - 1) ≤
        ((univ \ D).filter fun e => l (g e).1 ≠ l (g e).2).card := by omega
    rw [sub_zero]
    exact_mod_cast hnat
  have hrank := anchor_rank g a (univ \ D) X 3 0 hs hdens f hf ha
  simpa using hrank

#print axioms covered_anchors

end RailBridge
