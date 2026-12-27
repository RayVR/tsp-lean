import LinkPairs.Orientation
import BalancedTurns.Color

/-!
# The first bit of the proper coloring

In a balanced orientation of a bipartite quartic graph the edges
with tails in a given class form a factor of degree two. Its two
perfect matchings receive colors different from the other two.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {p q : E → V} {A : Finset V}
variable {z : V → Bool}

omit [Fintype V] [DecidableEq E] in
private theorem same_tail (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    {u v : V} {e : E} (hu : e ∈ star g u) (hv : e ∈ star g v) :
    u = v ↔ z u = z v := by
  refine ⟨congrArg _,fun h => ?_⟩
  rcases (star_ends.mp hu).2 with rfl|rfl <;> rcases (star_ends.mp hv).2 with h₁|h₁ <;>
    first | exact h₁ | exact h₁.symm | rw [← h₁] at h; exact False.elim (hz e h) |
      rw [← h₁] at h; exact False.elim ((hz e).symm h)

omit [Fintype V] in
theorem tail_factor (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    {t : E → V} (ht : ∀ e, e ∈ star g (t e))
    (hd : ∀ v, (univ.filter fun e => t e = v).card = 2) (v : V) :
    ((univ.filter fun e => z (t e) = false) ∩ star g v).card = 2 := by
  let X := univ.filter fun e => z (t e) = false
  have he : (univ.filter fun e => t e = v) =
      if z v then star g v \ X else X ∩ star g v := by
    ext e
    by_cases hv : e ∈ star g v
    · have h := same_tail hz (ht e) hv
      cases h₁ : z v <;> simp [h,h₁,hv,X]
    have hn : t e ≠ v := fun h => hv (h ▸ ht e)
    cases h₁ : z v <;> simp [h₁,hv,hn]
  have hh := hd v
  rw [he] at hh
  cases h : z v
  · simpa only [h,Bool.false_eq_true,if_false] using hh
  have hc := card_sdiff_add_card_inter (star g v) X
  rw [inter_comm,hg.degree] at hc
  rw [h,if_pos rfl] at hh
  change (X ∩ star g v).card = 2
  omega

theorem Ends.colors (h : Ends g M p q) (hg : Quartic g)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hm : M ⊆ changes g l)
    (hs : ∀ i, Separated g (block l i))
    (he : ∀ i, endCount M p (block l i) = endCount M q (block l i))
    (hd : ∀ i, endCount M p (block l i) ≤ 12) :
    ∃ k, Proper g k ∧ ∀ a ∈ M, ∀ b ∈ M, z (p a) ≠ z (p b) → k a ≠ k b := by
  obtain ⟨t,ht,hp,hc⟩ := h.orient hg (fun e h => hz e (congrArg z h)) hm hs he hd
  obtain ⟨k,hk,hu⟩ := FactorSwap.proper_refinement hg hz (tail_factor hg hz ht hc)
  refine ⟨k,hk,fun a ha b hb hn hh => ?_⟩
  have hw := hu a b hh
  simp only [mem_filter,mem_univ,true_and,hp a ha,hp b hb] at hw
  exact hn (by simpa using hw)

#print axioms Ends.colors

end
end RailBridge.SixBlock
