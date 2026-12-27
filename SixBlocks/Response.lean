import SixBlocks.InternalPrice

/-!
# Internal repair for a prescribed boundary

Each of three prescriptions may choose a different even set of ports.
The extensions and the six deficits use one common paid set.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A : Finset V}

theorem count_true (x : E → Bool) (Q : Finset E) :
    (color x true ∩ Q).card = ∑ e ∈ Q, (x e).toNat := by
  rw [inter_comm,← filter_mem_eq_inter,card_filter]
  refine sum_congr rfl fun e _ => ?_
  cases he : x e <;> simp [color,he]

/-- An even prescription on the boundary can leave its entire
repair budget to the outside graph and keep one internal edge free. -/
def Responds (g : E → V × V) (S : Finset V) : Prop :=
  ∀ x : Fin 3 → E → Bool, (∀ j, Even (color (x j) true ∩ border g S).card) →
    ∃ p : Fin 3 → E → Bool, (∀ j e, e ∈ border g S → p j e = x j e) ∧
      (∀ j v, v ∈ S → Even (color (p j) true ∩ star g v).card) ∧
      ∀ {Y : Type} [DecidableEq Y] (P : Finset E) (f : Fin 3 × Bool → V → Y),
        (∀ i e, e ∈ inside g S → e ∈ color (p i.1) i.2 ∨ e ∉ P →
          f i (g e).1 = f i (g e).2) →
        2 * (∑ i, ((S.image (f i)).card - 1)) ≤ (inside g S ∩ P).card - 1

/-- An individual city needs no internal repairs. -/
theorem single_response (g : E → V × V) (h : S.card = 1) : Responds g S := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp h
  intro x hx
  have hs : border g {v} = star g v := by
    ext e
    simp [mem_border,Paired.star]
  refine ⟨x,by simp,fun j u hu => ?_,?_⟩
  · rw [mem_singleton.mp hu,← hs]
    exact hx j
  intro Y _ P f _
  simp

/-- A bipartite block with six ports and the internal cut condition
accepts all three even prescriptions at once. -/
theorem Separated.responds (hs : Separated g S) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hb : (border g S).card = 6)
    (hbip : ∃ z : V → Bool, ∀ e ∈ inside g S, z (g e).1 ≠ z (g e).2) :
    Responds g S := by
  intro x hx
  obtain ⟨p,a,c,hp,hi,ht⟩ := hs.extend_three hg hl hb hbip x (by
    intro j
    rw [← count_true]
    exact hx j)
  refine ⟨p,hp,fun j v hv => ?_,?_⟩
  · rw [inter_comm]
    exact ((ht j).2 v hv true).1
  intro Y _ P f hf
  exact internal_price hg hs hb hi ht P f hf

#print axioms single_response
#print axioms Separated.responds

end
end RailBridge.SixBlock
