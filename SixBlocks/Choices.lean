import SixBlocks.Repaired
import Mathlib.Combinatorics.Hall.Basic

/-!
# A different repair edge for each complementary pair

Each local choice specifies one edge. Add it to the color that lacks it.
If this operation connects both colors in the block, the quotient
connects the global rows. No repair needs a link.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {W F : Type} [Fintype F] [DecidableEq F] {d : F → W × W} {t : Hub → W}
    {k m : ℕ} {T : Fin m → Fin 3 → F}

/-- Each pair has one possible repair. Different pairs use distinct edges.
The parity test counts the port ends. Each marked triple must have
edges of the two colors for each choice. -/
def Choices (d : F → W × W) (t : Hub → W) (k : ℕ) (T : Fin m → Fin 3 → F) : Prop :=
  ∀ x : Hub → Bool, (∃ b, (color x b).card = 2) →
    ∃ (y : Fin k → F → Bool) (e : Fin k → F), Function.Injective e ∧
      (∀ j i, PathSubtour.Nonconstant (y j ∘ T i)) ∧
      ∀ j b, (∀ f : W → ZMod 2,
        (∑ u ∈ color (y j) b, (f (d u).1 + f (d u).2)) +
          (∑ w ∈ color x b, f (t w)) = 0) ∧
        Connected d (insert (e j) (color (y j) b))

/-- Different pairs can have different requests on the ports.
With n requests, the block can avoid k minus n prescribed edges. -/
theorem Choices.assign {n : ℕ} (hc : Choices d t k T) (P : Finset F)
    (hk : n + P.card ≤ k) (x : Fin n → Hub → Bool)
    (hx : ∀ i, ∃ b, (color (x i) b).card = 2) :
    ∃ (y : Fin n → F → Bool) (e : Fin n → F), Function.Injective e ∧
      (∀ j, e j ∉ P) ∧ (∀ j i, PathSubtour.Nonconstant (y j ∘ T i)) ∧
      ∀ j b, (∀ f : W → ZMod 2,
        (∑ u ∈ color (y j) b, (f (d u).1 + f (d u).2)) +
          (∑ w ∈ color (x j) b, f (t w)) = 0) ∧
        Connected d (insert (e j) (color (y j) b)) := by
  choose y e he hm h using fun j => hc (x j) (hx j)
  let R (j) := univ.image (e j) \ P
  have hall (B : Finset (Fin n)) : B.card ≤ (B.biUnion R).card := by
    rcases B.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    refine le_trans ?_ (card_le_card (subset_biUnion_of_mem R hi))
    have h₁ : (univ.image (e i)).card = k := by rw [card_image_of_injective _ (he i)]; simp
    have h₂ := card_le_univ B
    rw [Fintype.card_fin] at h₂
    have h₃ := card_le_card (inter_subset_right (s₁ := univ.image (e i)) (s₂ := P))
    have h₄ := card_sdiff_add_card_inter (univ.image (e i)) P
    unfold R
    omega
  obtain ⟨a,ha,hs⟩ := (all_card_le_biUnion_card_iff_exists_injective R).mp hall
  choose u hu using fun i => (mem_image.mp (mem_sdiff.mp (hs i)).1).imp fun _ h => h.2
  refine ⟨fun i => y i (u i),a,ha,fun i => (mem_sdiff.mp (hs i)).2,
    fun j i => hm j (u j) i,fun j b => ?_⟩
  rw [← hu j]
  exact h j (u j) b

#print axioms Choices.assign

end
end RailBridge.SixBlock
