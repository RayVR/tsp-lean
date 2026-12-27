import BalancedTurns.Pins

/-!
# Count the changes across the four links

At the cut, the total number of changes is a sum of four distances
between bits. The two interior boundaries account for all other edges.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

theorem FourLinks.boundary_eq (h : FourLinks g S a b c d) (r : S) (s : ↥Sᶜ)
    (f : V → Bool) :
    boundary g f = boundary (interior (sideGraph g S) r) (fun u => f u.val) +
      boundary (interior (sideGraph g Sᶜ) s) (fun v => f v.val) +
      (jump (f (pin g S a)) (f (pin g Sᶜ a)) + jump (f (pin g S b)) (f (pin g Sᶜ b)) +
       jump (f (pin g S c)) (f (pin g Sᶜ c)) + jump (f (pin g S d)) (f (pin g Sᶜ d))) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h.ne
  have ha : a ∉ ({b,c,d} : Finset E) := by simp [hab,hac,had]
  have hb : b ∉ ({c,d} : Finset E) := by simp [hbc,hbd]
  have hc : c ∉ ({d} : Finset E) := by simp [hcd]
  have he : (∑ e ∈ border g S, jump (f (pin g S e)) (f (pin g Sᶜ e))) =
      jump (f (pin g S a)) (f (pin g Sᶜ a)) + jump (f (pin g S b)) (f (pin g Sᶜ b)) +
      jump (f (pin g S c)) (f (pin g Sᶜ c)) + jump (f (pin g S d)) (f (pin g Sᶜ d)) := by
    rw [h.cut,sum_insert ha,sum_insert hb,sum_insert hc,sum_singleton]
    ac_rfl
  rw [← he,border,sum_filter]
  unfold boundary
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hl : (g e).1 ∈ S <;> by_cases hr : (g e).2 ∈ S <;>
    simp [Paired.interior,sideGraph,sideVertex,hl,hr,pin,jump,eq_comm]

omit [Fintype V] [DecidableEq E] in
theorem interior_at_link (r : S) (he : e ∈ border g S) :
    interior (sideGraph g S) r e = (r,r) := by
  have hn := mem_border.mp he
  by_cases hl : (g e).1 ∈ S <;> by_cases hr : (g e).2 ∈ S <;>
    simp [Paired.interior,sideGraph,sideVertex,hl,hr] at hn ⊢

#print axioms FourLinks.boundary_eq


end
end RailBridge.FactorSwap
