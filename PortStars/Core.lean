import SixBlocks.InternalPrice

/-!
# The repair price on the core

At each city in the core both colors have degree two.
The internal edges of the core alone pay for all core labels.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A B Z U : Finset V} {x y : E → Bool} {z : V → Bool}
    {v : V} {e : E}
    {Y : Type} [DecidableEq Y] {p : Fin 3 → E → Bool}

private theorem core_pair (hg : Quartic g) (hs : Separated g S) (hn : S.Nonempty)
    (hd : ∀ v ∈ S, (star g v ∩ color y true).card = 2)
    (P : Finset E) (f : Bool → V → Y)
    (hf : ∀ b e, e ∈ inside g S → e ∈ color y b ∨ e ∉ P →
      f b (g e).1 = f b (g e).2) :
    6 * (∑ b, ((S.image (f b)).card - 1)) ≤ (inside g S ∩ P).card - 1 := by
  obtain ⟨u,_⟩ := hn
  let C b := inside g S ∩ changes g (f b)
  have ha : (C true).card + (C false).card ≤ (inside g S ∩ P).card := (pair_changes P f hf).2
  have h (b : Bool) : 6 * ((S.image (f b)).card - 1) ≤ (C b).card - 1 := by
    have ht : Fits g S y u (!b) := by
      intro v hv c
      rw [unforced_degree hg (hd _ hv)]
      exact ⟨even_two,by omega⟩
    have h₁ := row_count hg hs ht b (f b) (fun e he h => hf b e he (.inl h))
    exact (Or.resolve_right h₁ (by simp)).1
  rw [Fintype.sum_bool]
  have := h true
  have := h false
  omega

theorem core_price (hg : Quartic g) (hs : Separated g S) (hn : S.Nonempty)
    (hd : ∀ j, ∀ v ∈ S, (star g v ∩ color (p j) true).card = 2)
    (P : Finset E) (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i e, e ∈ inside g S → e ∈ color (p i.1) i.2 ∨ e ∉ P →
      f i (g e).1 = f i (g e).2) :
    2 * (∑ i, ((S.image (f i)).card - 1)) ≤ (inside g S ∩ P).card - 1 := by
  have h := sum_le_sum (s := univ) (fun j _ =>
    core_pair hg hs hn (hd j) P (fun b => f (j,b)) (fun b => hf (j,b)))
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [Fintype.sum_prod_type]
  dsimp only at h
  omega

#print axioms core_price

end
end RailBridge.SixBlock
