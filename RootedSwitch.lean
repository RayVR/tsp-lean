import SquareOddLift
import FiberDelete

/-!
# Connectivity from the values on the switches

A function with equal values on each switched square satisfies the heavy equalities there.
At most one more heavy edge is missing in each fiber.
-/

namespace FundamentalMatch

open Finset FractionalCuts

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W]
    {v : (I × Bool × Bool) ≃ W}
    {M H : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M)
    (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))

include hs hM hMi hHi hc hv

/-- A function constant on each switched square and each retained edge is constant on the graph. -/
theorem rooted_switch_connected
    (S T : Finset I) (D : Finset (I × Bool))
    (hone : ∀ x ∈ D, ∀ y ∈ D, pi (v (x.1,x.2,false)) = pi (v (y.1,y.2,false)) → x = y)
    (hconn : RailBridge.Connected (squareEnds v pi) (S ∪ T))
    (b : ↥T → W × W) (hb : ∀ i, (pi (b i).1, pi (b i).2) = squareEnds v pi i.val)
    (f : W → Bool) (hf : Invariant M f)
    (hkeep : ∀ x : I × Bool, x.1 ∉ S → x ∉ D → f (v (x.1,x.2,false)) = f (v (x.1,x.2,true)))
    (hsw : ∀ i ∈ S, ∀ d, f (v (i,false,d)) = f (v (i,true,d)))
    (hlinks : ∀ i, f (b i).1 = f (b i).2)
    (hSagree : ∀ i ∈ S, ∀ t, f (v (i,t,false)) = f (v (i,t,true))) :
    ∀ i j, f i = f j := by
  have hfc : FiberConstant pi f := by
    refine fiber_delete hM hMi hHi hc hv (univ \ D) ?_ f hf ?_
    · intro i j hi hj hp
      simp only [mem_sdiff, mem_univ, true_and, not_not] at hi hj
      exact hone i hi j hj hp
    · intro y hy
      have hyD : y ∉ D := (mem_sdiff.mp hy).2
      by_cases hyS : y.1 ∈ S
      · exact hSagree y.1 hyS y.2
      · exact hkeep y hyS hyD
  let b' : ↥(S ∪ T) → W × W := fun i =>
    if hi : i.val ∈ S then
      (v (i.val, false, false), v (i.val, true, false))
    else
      b ⟨i.val, (mem_union.mp i.property).resolve_left hi⟩
  have hb' : ∀ i : ↥(S ∪ T), (pi (b' i).1, pi (b' i).2) = squareEnds v pi i.val := by
    intro i
    by_cases hi : i.val ∈ S
    · simp [b', hi, squareEnds]
    · simp [b', hi, hb ⟨i.val, (mem_union.mp i.property).resolve_left hi⟩]
  refine tower_connected hs hconn (Subtype.val : {p : W × W // pi p.1 = pi p.2} → W × W)
    (fun g hg p q hpq => hg ⟨(p, q), hpq⟩) b' hb' f ?_
  rintro (e | i)
  · exact hfc e.1.1 e.1.2 e.2
  · by_cases hi : i.val ∈ S
    · simp [b', hi, hsw i.val hi false]
    · simp [b', hi, hlinks ⟨i.val, (mem_union.mp i.property).resolve_left hi⟩]

#print axioms rooted_switch_connected

end FundamentalMatch
