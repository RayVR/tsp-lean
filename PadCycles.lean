import DirectedSystems
import Mathlib.Tactic

/-!
The map `pad` acts on a larger type from a map on the range of an injection.
It uses the core map on the range, keeps other points the same, and then uses a permutation.
-/

namespace DirectedGap

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

omit [DecidableEq W] [DecidableEq X] in
private theorem sum_range_zero (ι : X ↪ W) (g : W → ℝ)
    (hg : ∀ u, u ∉ Set.range ι → g u = 0) :
    (∑ u, g u) = ∑ i, g (ι i) := by
  symm
  exact Fintype.sum_of_injective ι ι.injective (fun i => g (ι i)) g hg (fun _ => rfl)

omit [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] in
/-- The permutation `θ` acts after the extension of `R` to all points. -/
noncomputable def pad (ι : X ↪ W) (θ : Equiv.Perm W) (R : X → X) (u : W) : W :=
  θ (Function.extend ι (ι ∘ R) id u)

omit [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] in
/-- On the range of `ι`, `pad ι θ R` is equal to `θ` after `R`. -/
theorem pad_apply (ι : X ↪ W) (θ : Equiv.Perm W) (R : X → X) (u : X) :
    pad ι θ R (ι u) = θ (ι (R u)) := by
  simp [pad, ι.injective.extend_apply]

omit [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] in
/-- At each point that is not in the range of `ι`, the two maps agree. -/
theorem pad_outside (ι : X ↪ W) (θ : Equiv.Perm W) (R : X → X) {u : W} (hu : u ∉ Set.range ι) :
    pad ι θ R u = θ u := by
  simp [pad, Function.extend_apply' (f := ι) (ι ∘ R) id u hu]

omit [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] in
/-- If `R` is bijective, `pad ι θ R` is bijective. -/
theorem pad_bijective (ι : X ↪ W) (θ : Equiv.Perm W) (R : X → X) (hR : Function.Bijective R) :
    Function.Bijective (pad ι θ R) :=
  by
    classical
    let e : Equiv.Perm X := Equiv.ofBijective R hR
    let j := Equiv.ofInjective ι ι.injective
    have he : pad ι θ R = θ ∘ (e.extendDomain j) := by
      funext u
      by_cases hu : u ∈ Set.range ι
      · obtain ⟨x,rfl⟩ := hu
        rw [pad_apply,Function.comp_apply]
        exact congrArg θ (e.extendDomain_apply_image j x).symm
      · rw [pad_outside ι θ R hu,Function.comp_apply,
          e.extendDomain_apply_not_subtype j hu]
    rw [he]
    exact θ.bijective.comp (e.extendDomain j).bijective

omit [DecidableEq W] [DecidableEq X] in
/-- The sum of the two costs is an upper bound on the new cost. -/
theorem pad_cost (ι : X ↪ W) (θ : Equiv.Perm W) (R : X → X) (hR : Function.Bijective R)
    (c : W → W → ℝ) (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    (∑ u, c u (pad ι θ R u)) ≤ (∑ i, c (ι i) (ι (R i))) + ∑ u, c u (θ u) := by
  let F := pad ι 1 R
  have hp (u : W) : pad ι θ R u = θ (F u) := rfl
  calc
    _ ≤ ∑ u, (c u (F u) + c (F u) (θ (F u))) :=
      Finset.sum_le_sum fun u _ => hp u ▸ htri u (F u) (θ (F u))
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [sum_range_zero ι (fun u => c u (F u))]
        · simp [F,pad_apply]
        · intro u hu
          simp [F,pad_outside ι 1 R hu,h0]
      exact Fintype.sum_bijective F (pad_bijective ι 1 R hR) _ _ fun _ => rfl

/-- A cut that `θ` does not change has the same out-mass for `pad ι θ R` and for `R`. -/
theorem pad_mass (ι : X ↪ W) (θ : Equiv.Perm W) (R : X → X) (x : W → Bool)
    (hx : ∀ u, x (θ u) = x u) :
    outMass x (hit (pad ι θ R)) = outMass (x ∘ ι) (hit R) := by
  rw [outMass_hit, outMass_hit]
  rw [sum_range_zero ι (fun u => if x u = true ∧ x (pad ι θ R u) = false then (1 : ℝ) else 0)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [pad_apply, hx]
  · intro u hu
    simp [pad_outside ι θ R hu, hx]

omit [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] in
/-- If `R` has no fixed points and `θ` obeys the propagation condition, `pad ι θ R` has no fixed points. -/
theorem pad_ne (ι : X ↪ W) (θ : Equiv.Perm W) (R : X → X) (hR : ∀ i, R i ≠ i)
    (hθ : ∀ x : W → Bool, (∀ u, u ∉ Set.range ι → x (θ u) = x u) →
      (∀ u, x (θ u) = x u) ∧ ∀ v, ∃ a ∈ Set.range ι, x a = x v) :
    ∀ u, pad ι θ R u ≠ u := by
  intro u hfix
  by_cases hu : u ∈ Set.range ι
  · rcases hu with ⟨i, rfl⟩
    rw [pad_apply] at hfix
    let x : W → Bool := fun w => @ite Bool (w = ι i) (Classical.propDecidable _) true false
    have hxout : ∀ w, w ∉ Set.range ι → x (θ w) = x w := by
      intro w hw
      have hw1 : w ≠ ι i := fun h => hw ⟨i, h.symm⟩
      have hw2 : θ w ≠ ι i := fun h =>
        hw ⟨R i, (θ.injective (h.trans hfix.symm)).symm⟩
      simp [x, hw1, hw2]
    have hinv := (hθ x hxout).1 (ι (R i))
    have hne : ι (R i) ≠ ι i := fun h => hR i (ι.injective h)
    simp [x, hfix, hne] at hinv
  · rw [pad_outside ι θ R hu] at hfix
    let x : W → Bool := fun w => @ite Bool (w = u) (Classical.propDecidable _) true false
    have hxout : ∀ w, w ∉ Set.range ι → x (θ w) = x w := by
      intro w _
      by_cases hw : w = u
      · subst hw
        simp [x, hfix]
      · have hθw : θ w ≠ u := fun h => hw (θ.injective (h.trans hfix.symm))
        simp [x, hw, hθw]
    rcases (hθ x hxout).2 u with ⟨a, ha, hxa⟩
    have hau : a = u := by
      by_contra hne
      simp [x, hne] at hxa
    exact hu (hau ▸ ha)

#print axioms pad_apply
#print axioms pad_outside
#print axioms pad_bijective
#print axioms pad_cost
#print axioms pad_mass
#print axioms pad_ne

end DirectedGap
