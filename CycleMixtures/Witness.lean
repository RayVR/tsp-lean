import CycleMixtures.Profile

/-!
# A certificate for repeated path substitutions

The marked pair has a fixed probability and a fixed bound on the repair cost.
The inequality a ≤ 4b permits a new four-edge cut on vertices of weight zero.
-/

namespace RailBridge.CycleMixture
open Finset Uniform
noncomputable section

open Paired TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : E → Bool} {a b : ℝ}

/-- A certificate with one complementary pair and the uniform even law. -/
structure Witness (g : E → V × V) (x : E → Bool) (a b : ℝ) : Prop where
  quartic : Quartic g
  loopless : ∀ e, (g e).1 ≠ (g e).2
  even : ∀ d, EvenState g (color x d)
  prob : 0 ≤ a ∧ a ≤ 1
  small : a ≤ 4 * b
  weights : ∃ (u : Bool → V → ℝ) (w : V → ℝ) (d : Bool → Finset V → ℝ) (cap : ℝ),
    (∀ i, Covers g (color x i) (u i)) ∧ (∀ z, u false z + u true z ≤ w z) ∧
    (∀ i, Credit g (color x i) (u i) (d i)) ∧
    (∀ B, (∑ v ∈ B, w v) ≤ ∑ v ∈ univ \ B, w v →
      min (∑ v ∈ B, w v) (2 - d false B - d true B) ≤ cap) ∧ Fits g w cap a b

omit [Fintype V] [DecidableEq V] in
theorem other_color (x : E → Bool) : univ \ color x false = color x true := by
  ext e
  simp [color]

theorem Witness.tours [Nontrivial V] (h : Witness g x a b) (r : V) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (1 + 2*b) * objective c (graphPoint 4 g) := by
  obtain ⟨u,w,d,cap,hu,hw,hd,hcap,hf⟩ := h.weights
  have h1 := hu true
  have h2 := hd true
  rw [← other_color] at h1 h2
  refine ⟨h.quartic.feasible h.loopless,
    hf.tours r (quartic_joins h.quartic) (CycleMidpoint.quartic_even h.quartic)
      h.prob.1 h.prob.2 (by linarith [h.prob.1,h.small]) (I := Unit)
      (X := fun _ => color x false) (p := fun _ => 1) (u := fun _ => u false)
      (v := fun _ => u true) (d := fun _ => d false) (e := fun _ => d true)
      (fun _ => zero_le_one) (by simp) (fun _ => h.even false)
      (fun _ => hu false) (fun _ => h1) (fun z => by simpa using hw z)
      (fun _ => hd false) (fun _ => h2) (fun B hB => by simpa using hcap B hB)⟩

#print axioms Witness.tours

end
end RailBridge.CycleMixture
