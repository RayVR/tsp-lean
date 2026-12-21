import FlowRank

namespace RailBridge.Binary
open Finset
variable {V E : Type} {g : E → V × V} {x y : E → ZMod 2}

/-- The labels agree along each edge of color `a`. -/
def OnParts (g : E → V × V) (x : E → ZMod 2) (a : ZMod 2) (u : V → ZMod 2) : Prop :=
  ∀ e, x e = a → diff g u e = 0

/-- Start with labels that agree on a color.
Apply the difference equation on the opposite color and then on the initial color. -/
def TwoTransfers (g : E → V × V) (x y : E → ZMod 2) : Prop :=
  ∀ (a : ZMod 2) (u t d : V → ZMod 2), OnParts g x a u →
    (∀ e, x e = 1 + a → diff g t e = y e * diff g u e) →
    (∀ e, x e = a → diff g d e = y e * diff g t e) →
    ∀ i j, u i = u j

private lemma diff_shift (u v : V → ZMod 2) (a : ZMod 2) (e : E) :
    diff g (fun i => u i + a * v i) e = diff g u e + a * diff g v e := by
  simp only [diff]
  ring

private lemma TwoTransfers.constant (hh : TwoTransfers g x y)
    (f r q t d : V → ZMod 2) (hr : ∀ e, diff g r e = x e * diff g f e)
    (ht : ∀ e, diff g t e = x e * diff g q e + y e * diff g f e)
    (hd : ∀ e, diff g d e = y e * (diff g f e + diff g q e)) :
    ∀ i j, f i = f j := by
  have hu (a : ZMod 2) : ∀ i j, r i + a * f i = r j + a * f j := by
    apply hh a _ (fun i => t i + (1 + a) * q i) d
    · intro e he
      rw [diff_shift, hr, he, CharTwo.add_self_eq_zero]
    · intro e he
      rw [diff_shift, ht, diff_shift, hr, he]
      exact (by decide : ∀ a f q y : ZMod 2,
        (1 + a) * q + y * f + (1 + a) * q = y * ((1 + a) * f + a * f)) _ _ _ _
    · intro e he
      rw [hd, diff_shift, ht, he]
      exact (by decide : ∀ a f q y : ZMod 2,
        y * (f + q) = y * (a * q + y * f + (1 + a) * q)) _ _ _ _
  intro i j
  have hr' : r i = r j := by simpa using hu 0 i j
  simpa [hr'] using hu 1 i j

/-- The three divisions have independent label spaces modulo constants. -/
theorem TwoTransfers.independent (hh : TwoTransfers g x y) : Independent g (triple x y) := by
  intro f d hd hsum
  have hf2 : ∀ e, diff g (f 2) e = diff g (f 0) e + diff g (f 1) e :=
    diff_two_of_sum hsum
  have ht1 : ∀ e, diff g (d 1 + d 2) e = x e * diff g (f 2) e + y e * diff g (f 0) e := by
    intro e
    rw [diff_add, hd 1 e, hd 2 e]
    change y e * diff g (f 1) e + (x e + y e) * diff g (f 2) e = _
    rw [hf2 e]
    exact (by decide : ∀ x y a b : ZMod 2,
      y * b + (x + y) * (a + b) = x * (a + b) + y * a) _ _ _ _
  have hd1 : ∀ e, diff g (d 1) e = y e * (diff g (f 0) e + diff g (f 2) e) := by
    intro e
    rw [hd 1 e, hf2 e, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rfl
  have hf0 : ∀ u v, f 0 u = f 0 v :=
    hh.constant (f 0) (d 0) (f 2) (d 1 + d 2) (d 1) (hd 0) ht1 hd1
  have hdiff0 : ∀ e, diff g (f 0) e = 0 := fun e => sub_eq_zero.mpr (hf0 _ _)
  have hr1 : ∀ e, diff g (d 1 + d 2) e = x e * diff g (f 1) e := by
    intro e
    rw [ht1 e, hf2 e, hdiff0 e, zero_add, mul_zero, add_zero]
  have ht2 : ∀ e, diff g (d 1) e = x e * diff g 0 e + y e * diff g (f 1) e := by
    intro e
    have hd0 : diff g 0 e = 0 := by simp [diff]
    rw [hd0, mul_zero, zero_add]
    exact hd 1 e
  have hf1 : ∀ u v, f 1 u = f 1 v :=
    hh.constant (f 1) (d 1 + d 2) 0 (d 1) (d 1) hr1 ht2 (by
      intro e
      simpa [diff] using ht2 e)
  intro i v u
  fin_cases i
  · exact hf0 v u
  · exact hf1 v u
  · have hvu : f 0 v + f 1 v + f 2 v = f 0 u + f 1 u + f 2 u := by
      simpa [Fin.sum_univ_three] using hsum v u
    rw [hf0 v u, hf1 v u] at hvu
    exact add_left_cancel hvu

#print axioms TwoTransfers.independent

/-- The test also implies connectivity of the graph. -/
theorem TwoTransfers.connected [Fintype E] (hh : TwoTransfers g x y) : Connected g univ := by
  intro b hb u v
  let f : V → ZMod 2 := fun i => if b i then 1 else 0
  have hc (e : E) : diff g f e = 0 := by simp [diff, f, hb e (mem_univ _)]
  have he := hh 0 f 0 0 (fun e _ => hc e)
    (fun e _ => by simp [hc, show diff g 0 e = 0 by simp [diff]])
    (fun e _ => by simp [diff]) u v
  cases hu : b u <;> cases hv : b v <;> simp_all [f]

open TSPRealTours FractionalCuts

/-- One pair of binary flows gives the same tour law for all symmetric metrics. -/
theorem TwoTransfers.tours [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]
    (hh : TwoTransfers g x y) (he : EvenState g univ) (hx : Flow g x) (hy : Flow g y)
    (o : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c o (l i) o) ≤ (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) *
        objective c (graphPoint 4 g) := by
  exact hh.independent.tours hh.connected he (triple_flow hx hy) o

#print axioms TwoTransfers.connected
#print axioms TwoTransfers.tours

end RailBridge.Binary
