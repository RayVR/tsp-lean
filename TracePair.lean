import PortTrace

/-!
# Prices for a two-port piece

A two-port piece has two ports at each end.
Use the even response for mode `0` and the full-red mode.
Use the odd response for modes `1` and `2`.
-/

namespace RailBridge.TwoPort
open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Bool → V} {B : Finset E}

private theorem response_port {S H : Finset E} {j : Fin 3}
    (hr : Response g a (decide (j = 0)) S H) :
    Response g (ends (fun p => a p.1) j) false S H := by
  refine ⟨hr.red, hr.blue, fun f => ?_⟩
  rw [hr.parity]
  fin_cases j <;> simp [ends, mate, CharTwo.add_self_eq_zero]

private theorem fullRed_even {S H : Finset E} (he : EvenState g univ)
    (hr : Response g a true S H) (i : Split) :
    FullRed g (fun p => a p.1) i S H := by
  refine ⟨fun f => ?_, hr.blue, fun z hz => Or.inl (hr.red z hz)⟩
  have hsum := sum_add_sum_compl S (fun e => f (g e).1 + f (g e).2)
  have hs := hr.parity f
  simp only [↓reduceIte] at hs
  rw [hs, zero_add] at hsum
  exact hsum.trans (he f)

/-- Give `TracePrices` for a two-port piece with `intact` weights. -/
theorem Piece.trace (hg : Piece g a B) (x : Fin 3 → ℝ) (t : ℝ)
    (h0 : x 0 + t = 1 / 3) (h12 : x 1 + x 2 = 2 / 3) :
    TracePrices g (fun p => a p.1) B x t intact := by
  have hbase := hg.four_port.trace
  refine ⟨hbase.total, hbase.prob, hbase.mass, ?_⟩
  intro w hw
  obtain ⟨S, H, hr, hprice⟩ := hg.price w hw
  refine ⟨fun j => ∑ e ∈ H (decide (j = 0)), w e, fun _ => ∑ e ∈ H true, w e,
    fun j _ => ⟨S (decide (j = 0)), H (decide (j = 0)), response_port (hr _), le_rfl⟩,
    fun i _ _ => ⟨S true, H true, fullRed_even hg.even (hr true) i, le_rfl⟩, ?_⟩
  rw [Fin.sum_univ_three, ← sum_mul, hbase.mass, one_mul]
  have hcomb :
      x 0 * (∑ e ∈ H true, w e) + x 1 * (∑ e ∈ H false, w e) + x 2 * (∑ e ∈ H false, w e) +
        t * (∑ e ∈ H true, w e) =
      (x 0 + t) * (∑ e ∈ H true, w e) + (x 1 + x 2) * (∑ e ∈ H false, w e) := by
    ring
  rw [h0, h12] at hcomb
  simp only [Fin.isValue, Fin.reduceEq, decide_false, decide_true]
  linarith

#print axioms Piece.trace

end RailBridge.TwoPort
