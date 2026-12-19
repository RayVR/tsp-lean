import CycleExpansion

/-!
# Necessary cut bound for port permutations

A four-thirds tour bound for all metrics gives four or more port arcs
across each nonconstant cut of the rails.
-/

namespace CyclePorts

open Finset RailBridge RailMixture FractionalCuts CutObjectives TSPRealTours

/-- A four-thirds tour bound for all metrics gives four or more cut arcs. -/
theorem four_of_bound {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (C : Equiv.Perm (E × Bool)) (r : W) (L : E → List W)
    (hdisj : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hcover : ∀ v, ∃ e, v ∈ L e)
    (hL : ∀ e, 2 ≤ (L e).length)
    (hm : ∀ c : W → W → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v z, c u z ≤ c u v + c v z) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤
        4/3 * ((∑ e, line c (L e)) + portSum r L C c / 2)) :
    ∀ g : E → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
  letI : Nonempty E := ⟨(hcover r).choose⟩
  intro g hg
  let P : Finset W := univ.filter fun v => g (component L v) = true
  have hP_port (j : E × Bool) : decide (portCity r L j ∈ P) = g j.1 := by
    simp [P, component_eq hdisj (portCity_mem r L hL j)]
  obtain ⟨e₁, e₂, hne⟩ := hg
  let u₁ := portCity r L (e₁, false)
  let u₂ := portCity r L (e₂, false)
  have hu₁ : decide (u₁ ∈ P) = g e₁ := hP_port (e₁, false)
  have hu₂ : decide (u₂ ∈ P) = g e₂ := hP_port (e₂, false)
  have hne_u : u₁ ≠ u₂ := by
    intro h
    apply hne
    rw [← hu₁, ← hu₂, h]
  letI : Nontrivial W := ⟨⟨u₁, u₂, hne_u⟩⟩
  have hP_nonempty : P.Nonempty := by
    cases h1 : g e₁ <;> cases h2 : g e₂
    · exact (hne (h1.trans h2.symm)).elim
    · exact ⟨u₂, by simpa [h2] using hu₂⟩
    · exact ⟨u₁, by simpa [h1] using hu₁⟩
    · exact (hne (h1.trans h2.symm)).elim
  have hP_ne_univ : P ≠ univ := by
    intro huniv
    have h1 : g e₁ = true := by simpa [huniv] using hu₁.symm
    have h2 : g e₂ = true := by simpa [huniv] using hu₂.symm
    exact hne (h1.trans h2.symm)
  obtain ⟨l, ht, hle⟩ :=
    hm (delta P) (delta_symm P) (fun u => by simp [delta]) (delta_triangle P)
  obtain ⟨x, hx, _, ho⟩ := tour_point ht
  have hlow : (2 : ℝ) ≤ pathCost (delta P) r l r := by
    rw [← ho (delta P) (delta_symm P), objective_delta hx.symm P]
    exact hx.subtour P hP_nonempty hP_ne_univ
  let δ : Bool → Bool → ℝ := fun a b => if a ≠ b then 1 else 0
  have hdelta : delta P = fun u v => δ (g (component L u)) (g (component L v)) := by
    funext u v
    simp [delta, δ, P]
  have hlines : ∑ e, line (delta P) (L e) = 0 := by
    rw [hdelta]
    refine sum_eq_zero fun e _ => ?_
    exact line_of_constant δ (fun _ => by simp [δ]) (g ∘ component L) (g e) (L e)
      (fun _ hu => congrArg g (component_eq hdisj hu))
  have hports :
      portSum r L C (delta P) =
        ((univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card : ℝ) := by
    unfold portSum
    rw [← sum_boole]
    refine sum_congr rfl fun j _ => ?_
    simp [delta, hP_port]
  rw [hlines, zero_add, hports] at hle
  have h3 : 3 ≤ (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
    exact_mod_cast (show (3 : ℝ) ≤ ((univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card : ℝ) by
      linarith)
  have heven : Even (univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card := by
    let w : E × Bool → ZMod 2 := fun j => if g j.1 then 1 else 0
    have hterm (j : E × Bool) :
        (if g j.1 ≠ g (C j).1 then (1 : ZMod 2) else 0) = w j + w (C j) := by
      simp only [w]
      cases g j.1 <;> cases g (C j).1 <;> decide
    have hz :
        (((univ.filter fun j : E × Bool => g j.1 ≠ g (C j).1).card : ℕ) : ZMod 2) = 0 := by
      rw [← sum_boole, sum_congr rfl fun j _ => hterm j]
      simpa using factor_parity C univ univ (fun j => by simp [portDegree]; decide) w
    exact ZMod.eq_zero_iff_even.mp hz
  rcases heven with ⟨m, hm'⟩
  omega

#print axioms four_of_bound

end CyclePorts
