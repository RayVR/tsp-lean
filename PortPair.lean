import FourPort

/-!
# Two ports at each end

Each end has two ports.
A two-port piece is equivalent to a four-port shore that has two ports at each end.
-/

namespace RailBridge.TwoPort

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Port → V} {B : Finset E}

private theorem ends_odd (x : Bool → V) (j : Fin 3) (hj : j = 1 ∨ j = 2) (b : Bool) :
    ends (fun p => x p.1) j b = x b := by
  rcases hj with rfl | rfl <;> cases b <;> rfl

private theorem response_even {x : Bool → V} {S H : Finset E}
    (h : Response g (ends (fun p => x p.1) 0) false S H) :
    Response g x true S H := by
  refine ⟨h.red, h.blue, fun f => ?_⟩
  simpa [ends, mate, CharTwo.add_self_eq_zero] using h.parity f

private theorem response_odd {x : Bool → V} {j : Fin 3} (hj : j = 1 ∨ j = 2) {S H : Finset E}
    (h : Response g (ends (fun p => x p.1) j) false S H) :
    Response g x false S H := by
  refine ⟨h.red, h.blue, fun f => ?_⟩
  simpa [ends_odd x j hj] using h.parity f

/-- A two-port piece is equivalent to a four-port shore that has two ports at each end. -/
theorem piece_iff_four_port (g : E → V × V) (x : Bool → V) (B : Finset E) :
    Piece g x B ↔ FourPort g (fun p => x p.1) B := by
  refine ⟨Piece.four_port, fun h => ⟨?_, ?_⟩⟩
  · intro f
    rw [h.total f, Fintype.sum_prod_type]
    exact sum_eq_zero fun _ _ => by rw [Fintype.sum_bool, CharTwo.add_self_eq_zero]
  · intro w hw
    obtain ⟨S, H, hs, hprice⟩ := h.price w hw
    let j : Fin 3 := if (∑ e ∈ H 1, w e) ≤ ∑ e ∈ H 2, w e then 1 else 2
    have hj : j = 1 ∨ j = 2 := by
      dsimp only [j]
      split_ifs <;> simp
    refine ⟨fun t => cond t (S 0) (S j), fun t => cond t (H 0) (H j), ?_, ?_⟩
    · intro t
      cases t
      · exact response_odd hj (hs j)
      · exact response_even (hs 0)
    · have hmin : 2 * ∑ e ∈ H j, w e ≤ (∑ e ∈ H 1, w e) + ∑ e ∈ H 2, w e := by
        dsimp only [j]
        split_ifs with h12 <;> linarith
      simp only [Fin.sum_univ_three] at hprice
      dsimp only [cond]
      linarith

#print axioms piece_iff_four_port

end RailBridge.TwoPort
