import FourMixed
import OverlapCuts

/-!
# Cuts of a pair of factors in a graph without triangles

Each label on a cycle gives a color to its edges.
The labels differ at a vertex if and only if the two colors occur there.
-/

namespace RailBridge.Binary
open Paired Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} {x : E → ZMod 2}

/-- A lower bound on the number of mixed vertices gives the same bound on disagreements. -/
theorem OnParts.disagreement_of_mixed
    (hm : ∀ z, Parity g z → PathSubtour.Nonconstant z →
      4 ≤ (univ.filter fun v => ∃ e ∈ star g v, ∃ d ∈ star g v, z e ≠ z d).card)
    (hx : ∀ v a, ((star g v).filter fun e => x e = a).card = 2)
    {u w : V → ZMod 2} (hu : OnParts g x 0 u) (hw : OnParts g x 1 w) :
    (∀ v, u v = w v) ∨ 4 ≤ (univ.filter fun v => u v ≠ w v).card := by
  let c (v : V) (a : ZMod 2) := decide ((if a = 0 then u v else w v) = 1)
  let z (e : E) := c (g e).1 (x e)
  have hv (v : V) (e : E) (he : e ∈ star g v) : z e = c v (x e) := by
    by_cases hl : (g e).1 = v
    · simp only [z, hl]
    have hr : (g e).2 = v := by simpa [Paired.star, hl] using he
    rw [← hr]
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x e) with h | h
    · simp [z,c,h,sub_eq_zero.mp (hu e h)]
    · simp [z,c,h,sub_eq_zero.mp (hw e h)]
  have hp : Parity g z := by
    intro v
    have hc (a : ZMod 2) :
        (∑ e ∈ (star g v).filter (fun e => x e = a), (z e).toNat) = 2 * (c v a).toNat := by
      calc
        _ = ∑ _e ∈ (star g v).filter (fun e => x e = a), (c v a).toNat := by
          refine sum_congr rfl fun e he => ?_
          obtain ⟨he',h⟩ := mem_filter.mp he
          rw [hv v e he',h]
        _ = _ := by rw [sum_const,hx,smul_eq_mul]
    rw [← sum_filter_add_sum_filter_not (star g v) (fun e => x e = 0)]
    have heq : (star g v).filter (fun e => ¬x e = 0) = (star g v).filter (fun e => x e = 1) := by
      ext e
      simp only [mem_filter]
      rw [show (¬ x e = 0) ↔ x e = 1 from (show ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 by decide) _]
    rw [heq,hc,hc,← mul_add]
    exact even_two_mul _
  by_cases he : ∀ v, u v = w v
  · exact .inl he
  push_neg at he
  obtain ⟨v,hv'⟩ := he
  have hn : PathSubtour.Nonconstant z := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < ((star g v).filter fun e => x e = 0).card by rw [hx]; decide)
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((star g v).filter fun e => x e = 1).card by rw [hx]; decide)
    obtain ⟨hes,hxe⟩ := mem_filter.mp he
    obtain ⟨hds,hxd⟩ := mem_filter.mp hd
    refine ⟨e,d,?_⟩
    rw [hv v e hes,hv v d hds,hxe,hxd]
    simp only [c, if_true, one_ne_zero, if_false]
    exact (show ∀ a b : ZMod 2, a ≠ b → decide (a = 1) ≠ decide (b = 1) by decide) _ _ hv'
  right
  refine (hm z hp hn).trans (card_le_card ?_)
  intro q hq
  obtain ⟨e,he,d,hd,hne⟩ := (mem_filter.mp hq).2
  refine mem_filter.mpr ⟨mem_univ _, fun h => hne ?_⟩
  simp [hv q e he, hv q d hd, c, h]

#print axioms OnParts.disagreement_of_mixed
end RailBridge.Binary
