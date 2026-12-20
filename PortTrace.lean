import PortSplitMass

/-!
# A four-edge cut with variable root degree

The first three modes have two red edges. The fourth mode has four red edges.
An exchange of the colors gives red degree zero.
A red component can have two of the four ports. Its partition determines the allowed states on the other shore.
-/

namespace RailBridge.TwoPort
open Finset

variable {V E : Type} [Fintype E] [DecidableEq E]

/-- In the fourth mode the blue graph must connect internally.
A nonconstant red labeling must give the specified partition at the ports. -/
structure FullRed (g : E → V × V) (a : Port → V) (i : Split) (S H : Finset E) : Prop where
  even : EvenState g Sᶜ
  blue : Connected g (Sᶜ ∪ H)
  red : ∀ z : V → Bool, (∀ e ∈ S ∪ H, z (g e).1 = z (g e).2) →
    (∀ v w, z v = z w) ∨ ∃ k, i = some k ∧
      ∀ p, z (a p) = z (a (false,false)) ↔ p = (false,false) ∨ p = mate k

/-- The weights `x` and `t` specify the four modes.
Conditional on the last mode, `p` gives the distribution of red partitions.
The value `none` permits only a connected red graph. -/
structure TracePrices (g : E → V × V) (a : Port → V) (B : Finset E)
    (x : Fin 3 → ℝ) (t : ℝ) (p : Split → ℝ) : Prop where
  total : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = ∑ j, f (a j)
  prob : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  price : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
    ∃ (c : Fin 3 → ℝ) (d : Split → ℝ),
      (∀ j, 0 < x j → ∃ S H, Response g (ends a j) false S H ∧ (∑ e ∈ H, w e) ≤ c j) ∧
      (∀ i, 0 < t → 0 < p i → ∃ S H, FullRed g a i S H ∧ (∑ e ∈ H, w e) ≤ d i) ∧
      (∑ j, x j * c j) + t * (∑ i, p i * d i) ≤ (∑ e ∈ B, w e) / 6

def intact (i : Split) : ℝ := if i = none then 1 else 0

theorem FourPort.trace {g : E → V × V} {a : Port → V} {B : Finset E} (hg : FourPort g a B) :
    TracePrices g a B (fun _ => 1 / 3) 0 intact := by
  refine ⟨hg.total, fun i => by simp [intact]; split <;> norm_num, by simp [intact], ?_⟩
  intro w hw
  obtain ⟨S, H, hr, hp⟩ := hg.price w hw
  refine ⟨fun j => ∑ e ∈ H j, w e, fun _ => 0,
    fun j _ => ⟨S j, H j, hr j, le_rfl⟩, fun _ ht => False.elim (lt_irrefl _ ht), ?_⟩
  rw [← mul_sum, zero_mul, add_zero]
  linarith

#print axioms FourPort.trace

end RailBridge.TwoPort
