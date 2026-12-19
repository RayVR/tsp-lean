import Hexagon

/-!
# Bit sums for `Wiring`

The three slots at a vertex connect to three different edges.
The set of all assignments of edge bits gives an equal count for each local view.
It also gives an equal count for the two bit values on one edge.
-/

namespace Hexagon

open Finset
open scoped Classical

variable {V E : Type} (w : Wiring V E)

theorem Wiring.edge_injective (v : V) : Function.Injective (w.edge v) := by
  intro i j h
  rcases hpi : w.port.symm (v, i) with ⟨e, a⟩
  rcases hpj : w.port.symm (v, j) with ⟨e', b⟩
  have hee : e = e' := by simpa [Wiring.edge, hpi, hpj] using h
  subst hee
  have hi : w.port (e, a) = (v, i) := by rw [← hpi, Equiv.apply_symm_apply]
  have hj : w.port (e, b) = (v, j) := by rw [← hpj, Equiv.apply_symm_apply]
  cases a <;> cases b
  · exact congrArg Prod.snd (hi.symm.trans hj)
  · exact absurd (by rw [hi, hj]) (w.distinct e)
  · exact absurd (by rw [hj, hi]) (w.distinct e)
  · exact congrArg Prod.snd (hi.symm.trans hj)

theorem Wiring.view_sum [Fintype E] (v : V) (f : (Slot → Bool) → ℕ) :
    8 * (∑ r : E → Bool, f (w.view v r)) = Fintype.card (E → Bool) * ∑ t : Slot → Bool, f t := by
  let g : E → Slot := Function.invFun (w.edge v)
  have hg : ∀ i, g (w.edge v i) = i := Function.leftInverse_invFun (w.edge_injective v)
  have hcard : Fintype.card (Slot → Bool) = 8 := by decide
  calc
    8 * (∑ r : E → Bool, f (w.view v r))
        = ∑ _t : Slot → Bool, ∑ r : E → Bool, f (w.view v r) := by
          rw [sum_const, card_univ, hcard, smul_eq_mul]
    _ = ∑ t : Slot → Bool, ∑ r : E → Bool, f (fun i => w.view v r i ^^ t i) := by
          refine sum_congr rfl fun t _ => ?_
          let σ : (E → Bool) → (E → Bool) := fun r e => r e ^^ t (g e)
          have hσ : Function.Involutive σ := fun r => by
            funext e
            simp [σ, Bool.xor_assoc]
          rw [← Equiv.sum_comp (hσ.toPerm σ) (fun r => f (w.view v r))]
          refine sum_congr rfl fun r _ => congrArg f ?_
          funext i
          simp [Wiring.view, Function.Involutive.toPerm, σ, hg i, Bool.xor_comm, Bool.xor_assoc]
    _ = ∑ r : E → Bool, ∑ t : Slot → Bool, f (fun i => w.view v r i ^^ t i) := sum_comm
    _ = ∑ _r : E → Bool, ∑ t : Slot → Bool, f t := by
          refine sum_congr rfl fun r _ => ?_
          let τ : (Slot → Bool) → (Slot → Bool) := fun t i => w.view v r i ^^ t i
          have hτ : Function.Involutive τ := fun t => by
            funext i
            simp [τ, ← Bool.xor_assoc]
          exact Equiv.sum_comp (hτ.toPerm τ) f
    _ = Fintype.card (E → Bool) * ∑ t : Slot → Bool, f t := by
          rw [sum_const, card_univ, smul_eq_mul]

theorem light_sum {E : Type} [Fintype E] (e : E) (n : ℕ) (hn : n ≤ 2) (b : Bool) :
    2 * (∑ r : E → Bool, lightCount n (r e) b) = Fintype.card (E → Bool) * n := by
  let flipAll : (E → Bool) → (E → Bool) := fun r e' => !(r e')
  have hflip : Function.Involutive flipAll := fun r => by
    funext e'
    simp [flipAll]
  have hsym : ∑ r : E → Bool, lightCount n (r e) b = ∑ r : E → Bool, lightCount n (!(r e)) b :=
    (Equiv.sum_comp (hflip.toPerm flipAll) (fun r => lightCount n (r e) b)).symm
  have hpair : ∀ t : Bool, lightCount n t b + lightCount n (!t) b = n := by
    intro t
    interval_cases n <;> cases t <;> cases b <;> rfl
  calc
    2 * (∑ r : E → Bool, lightCount n (r e) b)
        = (∑ r : E → Bool, lightCount n (r e) b) + ∑ r : E → Bool, lightCount n (!(r e)) b := by
          rw [two_mul, ← hsym]
    _ = ∑ r : E → Bool, (lightCount n (r e) b + lightCount n (!(r e)) b) :=
          sum_add_distrib.symm
    _ = ∑ _r : E → Bool, n := sum_congr rfl fun r _ => hpair (r e)
    _ = Fintype.card (E → Bool) * n := by
          rw [sum_const, card_univ, smul_eq_mul]

#print axioms Wiring.edge_injective
#print axioms Wiring.view_sum
#print axioms light_sum

end Hexagon
