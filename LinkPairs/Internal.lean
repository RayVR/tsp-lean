import SixBlocks.InternalPrice
import SixBlocks.Tours

/-!
# Six spare internal edges for proper colors

Each of the six rows has degree two at every vertex.
Thus the internal label estimate needs no exceptional vertex.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {Y : Type} [DecidableEq Y]

omit [Fintype V] in
private theorem full_row (hg : Quartic g) (hs : Separated g S) {y : E → Bool}
    (hy : ∀ v b, (color y b ∩ star g v).card = 2)
    (b : Bool) (f : V → Y)
    (hf : ∀ e ∈ inside g S, e ∈ color y b → f (g e).1 = f (g e).2)
    (hd : 0 < (S.image f).card - 1) :
    6 * ((S.image f).card - 1) + 6 ≤ (inside g S ∩ changes g f).card := by
  obtain ⟨v,_⟩ := nonempty_of_ne_empty (show S ≠ ∅ by intro h; simp [h] at hd)
  have ht : Fits g S y v (!b) := by
    intro w _ c
    rw [inter_comm,hy]
    exact ⟨by decide,by omega⟩
  have hn : b ≠ !b := by cases b <;> decide
  exact ((row_count hg hs ht b f hf).resolve_right (fun h => hn h.1)).2 hd hn

omit [Fintype V] in
private theorem full_pair (hg : Quartic g) (hs : Separated g S) {y : E → Bool}
    (hy : ∀ v b, (color y b ∩ star g v).card = 2)
    (f : Bool → V → Y)
    (hf : ∀ b e, e ∈ inside g S → e ∈ color y b ∨ e ∉ P → f b (g e).1 = f b (g e).2) :
    6 * (∑ b, ((S.image (f b)).card - 1)) ≤ (inside g S ∩ P).card - 6 := by
  have hh := (pair_changes P f hf).2
  have hb (b) := full_row hg hs hy b (f b) (fun e he hm => hf b e he (.inl hm))
  dsimp only at hh
  have hl := hb true
  have hr := hb false
  rw [Fintype.sum_bool]
  omega

omit [Fintype V] in
theorem proper_internal (hg : Quartic g) (hs : Separated g S) (hk : Proper g k)
    (f : Fin 3 × Bool → V → Y)
    (hf : ∀ i : Fin 3 × Bool, ∀ e ∈ inside g S, e ∈ color (cut k i.1) i.2 ∨ e ∉ P →
      f i (g e).1 = f i (g e).2) :
    2 * (∑ i, ((S.image (f i)).card - 1)) ≤ (inside g S ∩ P).card - 6 := by
  have h := sum_le_sum (s := univ) fun j _ => full_pair hg hs
    (fun v b => two_at_star hk v j b) (fun b => f (j,b)) (fun b => hf (j,b))
  rw [Fintype.sum_prod_type]
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  dsimp only at h
  omega

#print axioms proper_internal

end
end RailBridge.SixBlock
