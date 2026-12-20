import PortExtend
import PortPair

/-!
# Two-terminal pieces in series

One vertex starts a chain. Two parallel edges attach the next piece.
-/

namespace RailBridge.TwoPort
open Finset

theorem single_piece :
    Piece (Empty.elim : Empty → Unit × Unit) (fun _ => ()) ∅ := by
  refine ⟨fun _ => by simp, fun _ _ => ⟨fun _ => ∅, fun _ => ∅, fun t => ⟨?_, ?_, ?_⟩, by simp⟩⟩
  · intro f _ i j
    exact congrArg f (Subsingleton.elim i j)
  · intro f _ i j
    exact congrArg f (Subsingleton.elim i j)
  · intro f
    cases t <;> simp [CharTwo.add_self_eq_zero]

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Bool → V} {h : F → W × W} {b : Bool → W}
    {B : Finset E} {C : Finset F}

/-- Connect the first terminals. Use the other two terminals as the new pair. -/
theorem series_piece (hl : Piece g a B) (hr : Piece h b C) :
    Piece (extend g (fun p => a p.1) h b)
      (fun t => if t then .inl (a true) else .inr (b true)) (B.disjSum (C.disjSum univ)) := by
  rw [piece_iff_four_port]
  have he : outside (fun p => a p.1) b =
      (fun p : Port => if p.1 then .inl (a true) else .inr (b true)) := by
    funext p
    obtain ⟨t,u⟩ := p
    cases t <;> rfl
  rw [← he]
  exact extend_piece hl.four_port hr

#print axioms single_piece
#print axioms series_piece

end RailBridge.TwoPort
