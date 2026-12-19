import RailOdd
import SquareChainIntervals

/-!
# Extreme points on chains of squares

A cut of complete paths is tight if four cap edges cross it.
Each interval between two squares gives such a cut.
-/

namespace RailBridge.Subdivision

open Finset RailMixture FractionalCuts

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem portCity_injective (r : X) (L : I → List X)
    (hnodup : ∀ i, (L i).Nodup) (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hL : ∀ i, 2 ≤ (L i).length) : Function.Injective (portCity r L) := by
  rintro ⟨i,b⟩ ⟨j,e⟩ h
  have hij : i = j := by
    by_contra hne
    apply hd i j hne (portCity_mem r L hL (i,b))
    rw [h]
    exact portCity_mem r L hL (j,e)
  subst j
  have hne := H_ne_D r L hnodup hL i
  cases b <;> cases e <;> simp [portCity, hne, hne.symm] at h ⊢

theorem extreme_of_four_caps (r : X) (L : I → List X)
    (hnodup : ∀ i, (L i).Nodup) (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ x, ∃ i, x ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hcard : 3 ≤ Fintype.card X) (C : Equiv.Perm (I × Bool))
    (hC : ∀ p, C (C p) ≠ p)
    {x : X → X → ℝ} (hx : SubtourFeasible x)
    (he : ∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) + portSum r L C c / 2)
    (hzero : ∀ d : I × Bool → ℝ, (∀ p, d (C p) = -d p) →
      (∀ f : I → Bool, (univ.filter fun p => f p.1 ≠ f (C p).1).card = 4 →
        ∑ p ∈ univ.filter (fun p => f p.1 ≠ f (C p).1), d p = 0) →
      ∀ p, d p = 0) :
    x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      ∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1 := by
  classical
  letI : Nonempty I := ⟨(hcover r).choose⟩
  have hcases := cap_entries r L C hcard hx he
  refine ⟨extreme_of_cap_equations hcard hx _ (portCity_injective r L hnodup hd hL) C ?_ ?_, ?_⟩
  · intro d halt hcut
    apply hzero d halt
    intro f h4
    let F := f ∘ RailMixture.component L
    have hF (p) : F (portCity r L p) = f p.1 :=
      congrArg f (component_eq hd (portCity_mem r L hL p))
    have hnon : PathSubtour.Nonconstant F := by
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (univ.filter fun p => f p.1 ≠ f (C p).1).card by
        rw [h4]; decide)
      exact ⟨portCity r L p, portCity r L (C p), by simp only [hF]; exact (mem_filter.mp hp).2⟩
    let δ := fun i j : Bool => if i ≠ j then (1 : ℝ) else 0
    have hcost : objective (fun u v => δ (F u) (F v)) x = 2 := by
      rw [he _ (fun _ _ => by simp only [δ, ne_comm])]
      have hpath (p) : line (fun u v => δ (F u) (F v)) (L p) = 0 :=
        line_of_constant δ (fun _ => by simp [δ]) F (f p) (L p)
          (fun _ hu => congrArg f (component_eq hd hu))
      simp only [hpath, sum_const_zero, zero_add, portSum, hF, δ, sum_boole, h4]
      norm_num
    simpa only [hF] using hcut hC F hnon hcost
  · intro u v hu hv
    rcases hcases u v with h | h | h
    · exact (hu.ne' h).elim
    · exact (hv.ne h).elim
    exact h.2
  intro u v
  rcases hcases u v with h | h | h
  · exact .inl h
  · exact .inr (.inr h)
  exact .inr (.inl h.1)

theorem square_chain_extreme {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool)) (t : (B × Fin n) × Bool → Bool)
    (r : X) (L : (B × Fin n) × Bool → List X)
    (hd : ∀ p q, p ≠ q → (L p).Disjoint (L q))
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hcard : 3 ≤ Fintype.card X) (hnodup : ∀ p, (L p).Nodup)
    {x : X → X → ℝ} (hx : SubtourFeasible x)
    (he : ∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps (chainPerm (by omega) R) t) c / 2) :
    x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      ∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1 := by
  let a := chainPerm (by omega : 2 ≤ n) R
  have hC (p) : squareCaps a t (squareCaps a t p) ≠ p := by
    obtain ⟨⟨b, s⟩, k, rfl⟩ := sidePort_cases a t p
    have hu : sidePort a t (twin (b, s)) k ≠ sidePort a t (b, s) k := by
      intro h
      have h' := (squareSlots a t).injective (a₁ := (b, k, !s)) (a₂ := (b, k, s)) h
      simp at h'
    cases k <;> simpa using hu
  exact extreme_of_four_caps r L hnodup hd hcover hL hcard _ hC hx he
    (square_chain_intervals hn R a (chainPerm_end _ R) (chainPerm_step _ R) t)

#print axioms square_chain_extreme
#print axioms extreme_of_four_caps

end RailBridge.Subdivision
