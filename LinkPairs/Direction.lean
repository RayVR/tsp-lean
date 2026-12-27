import LinkPairs.Selection

/-!
# Prescribed directions on the selected links

Send one link each way. At each block the number of prescribed
tails and the number of prescribed heads equal the degree in
the chosen graph on the blocks.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {J : Type} [Fintype J] {z : V → Bool} {d : J → I × I} {u : J × Bool → E}

omit [Fintype I] [Fintype E] in
private theorem direction_count (hu : Function.Injective u) (hn : ∀ j, (d j).1 ≠ (d j).2)
    {p : E → V} (b : Bool)
    (hp : ∀ j c, l (p (u (j,c))) = if c = b then (d j).1 else (d j).2) (i : I) :
    endCount (univ.image u) p (block l i) = (star d i).card := by
  classical
  rw [endCount,filter_image,card_image_of_injective _ hu,card_filter,
    Fintype.sum_prod_type,Paired.star,card_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [mem_block,hp]
  by_cases h : (d j).1 = i
  · have h' : (d j).2 ≠ i := fun e => hn j (h.trans e.symm)
    cases b <;> simp [h,h']
  cases b <;> simp [h]

omit [Fintype I] in
theorem LinkSelection.directions (h : LinkSelection g l z d u)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) :
    ∃ p q, Ends g (univ.image u) p q ∧
      (∀ i, endCount (univ.image u) p (block l i) = (star d i).card) ∧
      (∀ i, endCount (univ.image u) q (block l i) = (star d i).card) ∧
      ∀ j, z (p (u (j,true))) ≠ z (p (u (j,false))) := by
  let a (j b) := pin g (block l (d j).1) (u (j,b))
  let f (j b) := pin g (block l (d j).2) (u (j,b))
  let t := fun i : J × Bool => if i.2 then a i.1 i.2 else f i.1 i.2
  let w := fun i : J × Bool => if i.2 then f i.1 i.2 else a i.1 i.2
  let p := Function.extend u t (fun e => (g e).1)
  let q := Function.extend u w (fun e => (g e).2)
  have hp (i) : p (u i) = t i := h.inject.extend_apply _ _ i
  have hq (i) : q (u i) = w i := h.inject.extend_apply _ _ i
  have he (j b) := parallel_ends (h.distinct j) (h.between j b)
  refine ⟨p,q,?_,direction_count h.inject h.distinct true ?_,
    direction_count h.inject h.distinct false ?_,?_⟩
  · intro e h₁
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp h₁
    rw [hp,hq]
    cases b
    · exact (he j false).2.2.symm.imp And.symm And.symm
    exact (he j true).2.2
  · intro j c
    rw [hp]
    cases c
    · exact (he j false).2.1
    exact (he j true).1
  · intro j c
    rw [hq]
    cases c
    · exact (he j false).1
    exact (he j true).2.1
  intro j
  rw [hp,hp]
  change z (a j true) ≠ z (f j false)
  have hk : z (a j true) = z (a j false) := h.same j
  rw [hk]
  unfold a f
  rcases (he j false).2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
    exact hz _
  rw [h₁,h₂]
  exact (hz _).symm

#print axioms LinkSelection.directions

end
end RailBridge.SixBlock
