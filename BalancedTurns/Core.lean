import BalancedTurns.Match
import BalancedTurns.Join

/-!
# One balanced four-edge join

Each shore has two ends of each class. Both possible bipartite
completions on each side have girth at least eight and small shores
at all cuts below ten. Either completion can supply the common list.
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

/-- Graph conditions for a balanced join. Loops may represent
edges outside a contracted piece. -/
structure BalancedJoin (g : E → V × V) (S : Finset V) (r : S) (s : ↥Sᶜ)
    (a b c d : E) (z : V → Bool) : Prop where
  left : FourLinks g S a b c d
  right : FourLinks g Sᶜ a b c d
  parts : ∀ e, (g e).1 ≠ (g e).2 → z (g e).1 ≠ z (g e).2
  same : z (pin g S b) = z (pin g S a)
  third : z (pin g S c) ≠ z (pin g S a)
  fourth : z (pin g S d) ≠ z (pin g S a)
  firstLeft : GoodClosure g S r a b c d
  firstRight : GoodClosure g Sᶜ s a b c d
  secondLeft : GoodClosure g S r a b d c
  secondRight : GoodClosure g Sᶜ s a b d c

/-- Every prescribed reference factor admits the same local
frequencies and the same allowance as a single uncut piece. -/
theorem BalancedJoin.fits {r : S} {s : ↥Sᶜ} (h : BalancedJoin g S r s a b c d z)
    (hg : Quartic g) (hx : ∀ v, (X ∩ star g v).card = 2) : FitsTurns g X g := by
  rcases h.left.matching hg h.parts h.same h.third h.fourth hx with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact h.left.join h.right hg r s h.parts h.third.symm (h.same.symm ▸ h.fourth.symm)
      h.firstLeft h.firstRight hx hu hv
  exact h.left.swap.join h.right.swap hg r s h.parts h.fourth.symm (h.same.symm ▸ h.third.symm)
    h.secondLeft h.secondRight hx hu hv

#print axioms BalancedJoin.fits


end
end RailBridge.FactorSwap
