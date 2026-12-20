import RootedSwitch
import SwitchedParity

/-!
# Connectivity with internal corrections

A parity correction may add edges in a circle.
The forest of switches and the retained heavy sides then give connectivity.
-/

namespace FundamentalMatch

open Finset

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W]
    {v : (I × Bool × Bool) ≃ W}
    {M H : W → W} {pi : W → F} (hs : Function.Surjective pi)
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))

include hs hM hMi hHi hc hv

theorem linked_connected {E J : Type} [Fintype E] [Fintype J] (m : E → W × W)
    (hmi : ∀ e, pi (m e).1 = pi (m e).2)
    (hinv : ∀ g : W → Bool, (∀ e, g (m e).1 = g (m e).2) → Invariant M g)
    (S T : Finset I) (D : Finset (I × Bool))
    (hone : ∀ x ∈ D, ∀ y ∈ D, pi (v (x.1,x.2,false)) = pi (v (y.1,y.2,false)) → x = y)
    (hforest : ∀ R ⊆ S, R.Nonempty → ∃ g : F → Bool,
      (∀ i ∈ T, g (squareEnds v pi i).1 = g (squareEnds v pi i).2) ∧
      Odd (R.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hconn : RailBridge.Connected (squareEnds v pi) (S ∪ T))
    (b : ↥T → W × W) (hb : ∀ i, (pi (b i).1, pi (b i).2) = squareEnds v pi i.val)
    (a : J → W × W) (ha : ∀ j, pi (a j).1 = pi (a j).2)
    (hpar : ∀ f : W → ZMod 2,
      (∑ e, (f (Sum.elim (linkedEdges v m S T D b) a e).1 +
        f (Sum.elim (linkedEdges v m S T D b) a e).2)) = 0)
    (f : W → Bool) (hf : ∀ e, f (Sum.elim (linkedEdges v m S T D b) a e).1 =
        f (Sum.elim (linkedEdges v m S T D b) a e).2) :
    ∀ i j, f i = f j := by
  have hpi : ∀ i t, pi (v (i,t,false)) = pi (v (i,t,true)) :=
    fun i t => by simpa [hv] using (hHi (v (i,t,false))).symm
  have hs' := switched_constant m hmi S T D b hb hpi hforest a ha hpar f hf
  refine rooted_switch_connected hs hM hMi hHi hc hv S T D hone hconn b hb f
    (hinv f fun e => hf (.inl (.inl e))) ?_ ?_ ?_ hs'
  · intro x hxs hxd
    exact hf (.inl (.inr (.inl ⟨x, mem_filter.mpr ⟨mem_univ _, hxs, hxd⟩⟩)))
  · intro i hsi d
    exact hf (.inl (.inr (.inr (.inl (⟨i,hsi⟩,d)))))
  · exact fun i => hf (.inl (.inr (.inr (.inr i))))

#print axioms linked_connected

end FundamentalMatch
