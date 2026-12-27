import LinkOrder.Requests
import LinkCuts.Sizes
import LinkCuts.OtherRows

/-!
# Use a subgraph with a cut bound as the initial region

Represent omitted edges by loops. A request of four ends at each
vertex leaves two edges outside any specified color in the subgraph.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}
variable {p : V → E → Bool} {U W : Finset V} {T : V → Finset E}

variable {d : E → I × I} {u : I → V}

theorem LinkCuts.connected (h : LinkCuts g Z) : Connected g univ := by
  intro f hf x y
  by_contra hn
  let B := univ.filter fun v => f v = f x
  have hb := h.bound B ⟨x,by simp [B]⟩ ⟨y,by simp [B,Ne.symm hn]⟩
  obtain ⟨e,he⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 8) hb)
  exact mem_border.mp he (by simp [B,hf e (mem_univ e)])

omit [Fintype V] in
theorem Spread.core [Nonempty I] (h : Spread d k) (hc : LinkCuts d Z)
    (he : ∀ e, (d e).1 ≠ (d e).2 → g e = Prod.map u u (d e)) :
    LabelBudget g (univ.image u) k Z := by
  intro Y _ P f hf
  let A := univ.image u
  let D := inside g A ∩ P
  have ht (i : Fin 3 × Bool) :
      (A.image (f i)).card - 1 ≤ repairRank d (color (cut k i.1) i.2) D := by
    unfold A
    rw [image_image]
    apply labels_le_repair_rank hc.connected
    intro e hh
    by_cases hn : (d e).1 = (d e).2
    · rw [hn]
    have hm : e ∈ inside g A := by
      rw [mem_inside,he e hn]
      exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
    have hy := hf i e hm (hh.imp_right fun hx hp => hx (mem_inter.mpr ⟨hm,hp⟩))
    rw [he e hn] at hy
    exact hy
  have hd := h.ranks hc hc.connected D
  rw [show D \ Z = inside g A ∩ (P \ Z) by ext; simp [D]; tauto] at hd
  exact (Nat.mul_le_mul_left 2 (sum_le_sum fun i _ => ht i)).trans hd

omit [Fintype V] in
private theorem choose_four [Nontrivial I] (hc : LinkCuts d Z)
    (hu : Function.Injective u) (he : ∀ e, (d e).1 ≠ (d e).2 → g e = Prod.map u u (d e))
    (p : V → E → Bool) (i : I) :
    ∃ D ⊆ star d i, D.card = 4 ∧ Request g p (u i) D := by
  obtain ⟨c,_,h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (t := univ) (s := star d i) (f := p (u i)) (n := 3) (fun _ _ => mem_univ _)
    (by rw [card_univ,Fintype.card_bool]; exact Nat.lt_of_lt_of_le (by decide) (hc.degree i))
  obtain ⟨D,hd,hn⟩ := exists_subset_card_eq (show 4 ≤ _ from h)
  refine ⟨D,hd.trans (filter_subset _ _),hn,?_,by rw [hn]; decide,?_⟩
  · intro e hx
    obtain ⟨h₁,h₂⟩ := star_ends.mp (mem_filter.mp (hd hx)).1
    rw [star_ends,he e h₁]
    exact ⟨fun h' => h₁ (hu h'),h₂.imp (congrArg u) (congrArg u)⟩
  exact fun a ha b hb => (mem_filter.mp (hd ha)).2.trans (mem_filter.mp (hd hb)).2.symm

omit [Fintype V] in
theorem CanPay.core [Nontrivial I] (hc : LinkCuts d Z)
    (hu : Function.Injective u) (he : ∀ e, (d e).1 ≠ (d e).2 → g e = Prod.map u u (d e))
    (p : V → E → Bool) : CanPay g p Z (univ.image u) (univ.image u) := by
  choose D hd hn hr using choose_four hc hu he p
  let F := Function.extend u D (fun _ => ∅)
  have hf (i) : F (u i) = D i := hu.extend_apply _ _ _
  refine ⟨Subset.rfl,F,?_,fun k hk => Spread.core ?_ hc he⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [hf]
    exact hr i
  intro i c
  have hh := hk (u i) (mem_image_of_mem _ (mem_univ i)) c
  rw [hf,hn] at hh
  exact le_trans (by omega : 2 ≤ ((D i).filter fun e => k e ≠ c).card)
    (card_le_card (filter_subset_filter _ (hd i)))

#print axioms CanPay.core

end
end RailBridge.SixBlock
