import PortStars.Spokes
import PortStars.Extension
import SixBlocks.Response

/-!
# A common price for three even prescriptions at an arbitrary boundary

Each pair has its own reserve. A degree-zero row can use only its own
reserve. Opposite colors cannot both have degree zero at the same city.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S A B Z U : Finset V} {x y : E → Bool} {z : V → Bool}
    {v : V} {e : E}

/-- Each reserve lies outside the core. At least three edges join
each city outside the core to the core. -/
structure PortBlock (g : E → V × V) (B S : Finset V) (T : Fin 3 → Finset V) : Prop where
  subset : S ⊆ B
  core : S.Nonempty
  separation : Separated g S
  links : ∀ v ∈ B \ S, 3 ≤ (spokes g S v).card
  reserve : ∀ j, PortReserve g B (T j)
  outside : ∀ j, Disjoint S (T j)
  distinct : ∀ i j, i ≠ j → Disjoint (T i) (T j)

variable {T : Fin 3 → Finset V} {p : Fin 3 → E → Bool}

private theorem even_both (hg : Quartic g)
    (he : Even (star g v ∩ color y true).card) (b : Bool) :
    Even (star g v ∩ color y b).card := by
  cases b
  · have h := complement_degree hg y v true
    rw [Bool.not_true] at h
    rw [Nat.even_iff] at he ⊢
    omega
  exact he

private theorem zero_unique (h : PortBlock g B S T) (hg : Quartic g)
    (hd : ∀ j, v ∉ T j → (star g v ∩ color (p j) true).card = 2)
    (i j : Fin 3 × Bool)
    (hi : (star g v ∩ color (p i.1) i.2).card = 0)
    (hj : (star g v ∩ color (p j.1) j.2).card = 0) : i = j := by
  have hit (k : Fin 3 × Bool) (hk : (star g v ∩ color (p k.1) k.2).card = 0) :
      v ∈ T k.1 := by
    by_contra hn
    rw [unforced_degree hg (hd k.1 hn)] at hk
    contradiction
  have he : i.1 = j.1 := Classical.byContradiction fun hn =>
    disjoint_left.mp (h.distinct _ _ hn) (hit i hi) (hit j hj)
  refine Prod.ext he (Classical.byContradiction fun hn => ?_)
  have hc := complement_degree hg (p j.1) v j.2
  rw [he,Bool.eq_not_of_ne hn] at hi
  omega

/-- Three arbitrary even prescriptions share the internal repair budget.
One internal edge can be exempt at every nonempty price level. -/
theorem PortBlock.responds (h : PortBlock g B S T)
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) : Responds g B := by
  intro x hx
  choose p hp hd using fun j => (h.reserve j).extend (fun v _ => hg.degree v) hl
    (x := x j) (by rw [← count_true];exact hx j)
  refine ⟨p,hp,fun j v hv => ?_,?_⟩
  · rw [inter_comm]
    exact (hd j v hv).1
  intro Y _ P f hf
  refine spoke_price hg h.subset h.core h.separation h.links ?_ ?_ ?_ P f hf
  · intro j v hv
    exact (hd j v (h.subset hv)).2 (disjoint_left.mp (h.outside j) hv)
  · intro i v hv
    exact even_both hg (hd i.1 v (mem_sdiff.mp hv).1).1 i.2
  intro v hv
  have hv' := (mem_sdiff.mp hv).1
  exact zero_unique h hg (fun j => (hd j v hv').2)

#print axioms PortBlock.responds

end
end RailBridge.SixBlock
