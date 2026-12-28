import TourAmplification.Segment
import ManyPairs.ParityRates

/-!
# Extra traversals with a prescribed parity

Use the graph with its given edge copies and prices.
The initial multiplicities specify the required parities on all cuts.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section

open RailBridge Paired FractionalCuts

variable {V E : Type} [Fintype E] {g : E → V × V} {b : E → ℕ} {y w : E → ℝ}

theorem crossing_plus (g : E → V × V) (b m : E → ℕ) (f : V → Bool) :
    crossing g (b + m) f = crossing g b f + crossing g m f := by
  rw [crossing,crossing,crossing,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split <;> simp

theorem price_plus (w : E → ℝ) (b m : E → ℕ) :
    price w (b + m) = price w b + price w m := by
  simp [price,mul_add,sum_add_distrib]

theorem Spans.plus (hb : Spans g b) (m : E → ℕ) : Spans g (b + m) := by
  intro f hf
  rw [crossing_plus]
  exact Nat.add_pos_left (hb f hf) _

private theorem crossing_bits (g : E → V × V) (b : E → ℕ) (f : V → Bool) :
    (crossing g b f : ZMod 2) =
      ∑ i : (Σ e : E, Fin (b e)),
        ((f (g i.1).1).toNat + (f (g i.1).2).toNat : ZMod 2) := by
  rw [crossing,Nat.cast_sum,Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  cases h : f (g e).1 <;> cases k : f (g e).2 <;>
    simp [h,k,show (1 : ZMod 2) + 1 = 0 by decide]

/-- The extra traversals make the initial degrees even.
Only cuts with odd initial multiplicity require mass one. -/
theorem even_extension [Fintype V] (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : ∀ e, 0 ≤ w e) (hy : ∀ e, 0 ≤ y e)
    (hc : ∀ f, Odd (crossing g b f) → 1 ≤ mass g y f) :
    ∃ m, (∀ f, Even (crossing g (b + m) f)) ∧ price w m ≤ ∑ e, y e * w e := by
  classical
  let d := fun i : (Σ e : E, Fin (b e)) => g i.1
  obtain ⟨S,_,hs,ho⟩ := odd_endpoint_set d
  have hcut (U : Finset V) (hu : Odd (U ∩ S).card) :
      1 ≤ ∑ e, y e * jump (decide ((g e).1 ∈ U)) (decide ((g e).2 ∈ U)) := by
    let f (v : V) := decide (v ∈ U)
    have heq : (univ.filter fun i => f (d i).1 ≠ f (d i).2).card = crossing g b f := by
      rw [card_filter,Fintype.sum_sigma,crossing]
      apply sum_congr rfl
      intro e _
      by_cases h : f (g e).1 = f (g e).2 <;> simp [d,h]
    have hh := (ho U).mp hu
    rw [heq] at hh
    simpa only [f,mass,jump,ne_eq,ite_not,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
      mul_ite,mul_zero,mul_one] using hc f hh
  obtain ⟨C,hC,hprice⟩ := weighted_parity_set hl S y hy hcut w hw
  let m : E → ℕ := fun e => if e ∈ C then 1 else 0
  refine ⟨m,fun f => ?_,?_⟩
  · have h : (crossing g m f : ZMod 2) = (crossing g b f : ZMod 2) := by
      rw [crossing_bits g b f]
      change _ = ∑ i, ((f (d i).1).toNat + (f (d i).2).toNat : ZMod 2)
      rw [hs (fun v => (f v).toNat),← hC (fun v => (f v).toNat),
        ← filter_univ_mem C,sum_filter,crossing,Nat.cast_sum]
      apply sum_congr rfl
      intro e _
      cases h : f (g e).1 <;> cases k : f (g e).2 <;>
        simp [m,h,k,show (1 : ZMod 2) + 1 = 0 by decide]
    rw [crossing_plus,← ZMod.eq_zero_iff_even,Nat.cast_add,h]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  · rw [← filter_univ_mem C,sum_filter] at hprice
    simpa [price,m,mul_ite] using hprice

#print axioms even_extension

end
end TourAmplification
