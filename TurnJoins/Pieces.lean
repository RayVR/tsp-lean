import TurnJoins.Balance
import BalancedTurns.Cuts

/-!
# A tree of bipartite pieces

Separate one piece at a time. Contract the rest to a vertex of this
piece and contract this piece to a vertex of the rest. The latter
graph can have further four-edge cuts. The last piece can also
be a balanced join with two temporary edges on each shore.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

/-- Successive four-edge joins of bipartite pieces. Each edge retains
its name under contraction. Both shores must be nonempty. -/
inductive TenPieces {E : Type} [Fintype E] [DecidableEq E] :
    {V : Type} → [Fintype V] → [DecidableEq V] → (E → V × V) → Prop where
  | one {V : Type} [Fintype V] [DecidableEq V] {g : E → V × V}
      (h : TenPiece g) : TenPieces g
  | balanced {V : Type} [Fintype V] [DecidableEq V] {g : E → V × V}
      {S : Finset V} {r : S} {s : ↥Sᶜ} {a b c d : E} {z : V → Bool}
      (h : BalancedJoin g S r s a b c d z) : TenPieces g
  | join {V : Type} [Fintype V] [DecidableEq V] {g : E → V × V}
      (S : Finset V) (r : S) (s : ↥Sᶜ) (h : (star (sideGraph g S) none).card = 4)
      (left : TenPiece (sideGraph g S))
      (right : TenPieces (sideGraph g Sᶜ)) : TenPieces g

/-- The same two frequencies and the same edge allowance survive
at every depth. No condition on the factor at the cuts is necessary. -/
theorem TenPieces.fits (h : TenPieces g) (hg : Quartic g)
    (hX : ∀ v, (X ∩ star g v).card = 2) : FitsTurns g X g := by
  induction h with
  | one hl => exact hl.full hg hX
  | balanced hl => exact hl.fits hg hX
  | @join V _ _ g S r s hc hl _ ih =>
    have h₁ : S ≠ univ := fun e => mem_compl.mp s.property (Finset.eq_univ_iff_forall.mp e s.val)
    have h₂ : Sᶜ ≠ univ := fun e => mem_compl.mp (Finset.eq_univ_iff_forall.mp e r.val) r.property
    have ha := side_quartic hg h₁ hc
    have hb := side_quartic hg h₂ (by rw [other_root,hc])
    have hx (v : S) : (X ∩ star (sideGraph g S) (some v)).card = 2 := by
      rw [side_star,hX]
    have hr := hl.root_two ha hx
    refine FitsTurns.splice hg ha hb r (hl.open_list ha ?_ r) (ih hb ?_)
    · exact fun | none => hr | some v => hx v
    rintro (_|v)
    · rwa [other_root]
    rw [side_star,hX]

#print axioms TenPieces.fits


end
end RailBridge.FactorSwap
