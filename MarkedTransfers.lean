import TwoTransfers
import BinaryAvoidance

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2} {z : V → ZMod 2}

/-- Each component of each color contains an even number of marks. -/
def BalancedMarks [Fintype V] (g : E → V × V) (x : E → ZMod 2) (z : V → ZMod 2) : Prop :=
  ∀ a u, OnParts g x a u → ∑ v, z v * u v = 0

/-- The intersections with the opposite color detect all label differences. -/
def DetectsMarks [Fintype V] (g : E → V × V) (x : E → ZMod 2) (z : V → ZMod 2) : Prop :=
  ∀ (a : ZMod 2) u, OnParts g x a u →
    (∀ w, OnParts g x (1 + a) w → ∑ v, z v * (u v * w v) = 0) → ∀ i j, u i = u j

/-- On each color the odd vertices of the chosen edges are the marks. -/
def RealizesMarks [Fintype V] [Fintype E] (g : E → V × V)
    (x y : E → ZMod 2) (z : V → ZMod 2) : Prop :=
  ∀ (a : ZMod 2) (u : V → ZMod 2),
    (∑ e, if x e = a then y e * diff g u e else 0) = ∑ v, z v * u v

/-- The two equal boundaries cancel in the union of the two edge sets. -/
theorem RealizesMarks.flow [Fintype V] [Fintype E] (hm : RealizesMarks g x y z) : Flow g y := by
  intro f
  have hsum : (∑ e, if x e = 0 then y e * diff g f e else 0) +
      (∑ e, if x e = 1 then y e * diff g f e else 0) = 0 := by
    rw [hm 0 f, hm 1 f, CharTwo.add_self_eq_zero]
  rw [← sum_add_distrib] at hsum
  refine Eq.trans ?_ hsum
  refine sum_congr rfl fun e _ => ?_
  generalize x e = b
  fin_cases b <;> simp

/-- The edge differences sum to zero in each color. -/
theorem Flow.color_zero [Fintype E] (hx : Flow g x) (he : EvenState g univ) (a : ZMod 2)
    (p : V → ZMod 2) : (∑ e, if x e = a then diff g p e else 0) = 0 := by
  have h := hx.even he (decide (a = 1)) p
  rw [Paired.color, sum_filter] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun e _ => ?_
  rw [diff, CharTwo.sub_eq_add]
  generalize x e = b
  fin_cases a <;> fin_cases b <;> simp

/-- A transfer gives zero sum of the initial labels at the marks of each component. -/
theorem mark_orthogonal [Fintype V] [Fintype E] (hr : RealizesMarks g x y z) (a : ZMod 2)
    (u w t : V → ZMod 2) (hw : OnParts g x a w)
    (he : ∀ p : V → ZMod 2, (∑ e, if x e = a then diff g p e else 0) = 0)
    (ht : ∀ e, x e = a → diff g t e = y e * diff g u e) :
    ∑ v, z v * (u v * w v) = 0 := by
  rw [← hr a]
  refine Eq.trans ?_ (he (fun v => t v * w v))
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x e = a
  · have hw' : w (g e).1 = w (g e).2 := sub_eq_zero.mp (hw e h)
    simp only [if_pos h, diff, hw', ← sub_mul, ← mul_assoc]
    rw [show t (g e).1 - t (g e).2 = _ from ht e h]
    rfl
  · simp only [if_neg h]

variable [Fintype V] [Fintype E]

/-- The same mark set can occur as the boundary in each color. -/
theorem BalancedMarks.realize (hb : BalancedMarks g x z) :
    ∃ y : E → ZMod 2, RealizesMarks g x y z := by
  classical
  let D (a : ZMod 2) := univ.filter fun e => x e ≠ a
  have hy (a : ZMod 2) := Uniform.marked_boundary (g := g) (D a) z (by
    intro u hu
    apply hb a
    exact fun e he => hu e (by simp [D, he]))
  choose b hD hw using hy
  refine ⟨fun e => b (x e) e, fun a u => ?_⟩
  rw [← hw a u]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x e = a
  · simp [h]
  · simp [h, hD a e (by simp [D, h])]

/-- An intersection of odd size prevents a solution with a nonconstant initial label. -/
theorem DetectsMarks.transfers (hz : DetectsMarks g x z)
    (hr : RealizesMarks g x y z) (hx : Flow g x) (he : EvenState g univ) :
    TwoTransfers g x y := by
  intro a u t d hu ht _
  apply hz a u hu
  intro w hw
  exact mark_orthogonal hr (1 + a) u w t hw (hx.color_zero he _) ht

/-- The last equation implies zero sums at the marks of the initial components. -/
theorem RealizesMarks.transfers (hr : RealizesMarks g x y z)
    (hx : Flow g x) (he : EvenState g univ)
    (htest : ∀ (a : ZMod 2) (u t : V → ZMod 2), OnParts g x a u →
      (∀ e, x e = 1 + a → diff g t e = y e * diff g u e) →
      (∀ w, OnParts g x a w → ∑ v, z v * (t v * w v) = 0) → ∀ i j, u i = u j) :
    TwoTransfers g x y := by
  intro a u t d hu ht hd
  exact htest a u t hu ht fun w hw => mark_orthogonal hr a t w d hw (hx.color_zero he _) hd

open TSPRealTours FractionalCuts

/-- Balanced marks with full rank modulo constants suffice for all symmetric metrics. -/
theorem DetectsMarks.tours [DecidableEq V] [Nontrivial V] (hz : DetectsMarks g x z)
    (hb : BalancedMarks g x z) (hx : Flow g x) (he : EvenState g univ) (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        objective c (graphPoint 4 g) := by
  obtain ⟨y, hr⟩ := hb.realize
  exact (hz.transfers hr hx he).tours he hx hr.flow o

#print axioms RealizesMarks.flow
#print axioms BalancedMarks.realize
#print axioms DetectsMarks.transfers
#print axioms RealizesMarks.transfers
#print axioms DetectsMarks.tours

end RailBridge.Binary
