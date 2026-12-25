import TourOrientation
import TwoCycleReduction
import QuarticWalkCost
import ParityCutTours

/-!
# The exact strength of one orientation on two odd cycles

Use one fixed path length of two or more. A single orientation on each
extreme input with one triangle and one other odd cap would imply the
connected parity-cut condition on every quartic graph of minimum cut four.
The converse gives the canonical orientation on every set of caps.
-/

namespace RailBridge

open Finset FractionalCuts Subdivision

/-- Replace one visit to the root on an Euler circuit by two new labels.
The number of labels increases by two. A cover projects at the same multiplier. -/
theorem Paired.Quartic.two_cycle_cover {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} (hg : Paired.Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (r : V) :
    ∃ Q : Equiv.Perm ((V ⊕ Bool) × Bool), TriangleAndCycle Q ∧
      (∀ p, p.1 ≠ (Q p).1) ∧
      (∀ z : V ⊕ Bool → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (Q p).1).card) ∧
      ∀ k, SimpleCover (fun p => (p.1,(Q p).1)) k → SimpleCover g k := by
  classical
  letI : Nonempty V := ⟨r⟩
  have hx := hg.feasible hl
  have hd (i j) : ∃ m : ℕ, (2 : ℝ) * graphPoint 4 g i j = m := by
    refine ⟨∑ e, TourCertificate.edgeUse (g e).1 (g e).2 i j,?_⟩
    simp only [graphPoint,Nat.cast_ofNat,Nat.cast_sum,edgeUse_cast_real]
    ring
  obtain ⟨R,hR,hs,hv⟩ := half_support_single_rotation hx hd
  refine ⟨_,Insertion.two_cycles r R hs,Insertion.loopless r hR,
    Insertion.four_cut r hR (rotation_cut hx R hv),fun k h => ?_⟩
  apply cover_of_sums _ (Insertion.project_cover r h)
  intro c hsym
  have hc := hv c hsym
  rw [graphPoint_cost _ _ _ hsym,Nat.cast_ofNat] at hc
  linarith

/-- Test one admissible orientation per extreme input at one fixed length.
The two universal statements can use different graphs and different counts. -/
theorem parity_cut_iff_one_orientation (n : ℕ) :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (g : E → V × V),
      Paired.Quartic g → (∀ e, (g e).1 ≠ (g e).2) → ConnectedParityCut g) ↔
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Equiv.Perm (I × Bool)),
      TriangleAndCycle R → (∀ p, p.1 ≠ (R p).1) →
      (∀ z : I → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (R p).1).card) →
      ∀ (a : City I (n+2)) (x : City I (n+2) → City I (n+2) → ℝ),
        Value a R x → x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} →
        HasTourOrientation x) := by
  constructor
  · intro h I _ _ _ R _ hR h4 a x hv hx
    apply Triangles.orientation_of_hull hR hx.1 hv
    apply (Doubled.parity_cut_iff_tours hR h4).mp _ n
    exact fun m => ⟨m+1,by omega,h _ _ _ (Doubled.quartic (by omega) hR h4)
      (Doubled.loopless hR)⟩
  intro h V E _ _ _ _ g hg hl
  let r := Classical.arbitrary V
  obtain ⟨R,ht,hR,h4,hback⟩ := hg.two_cycle_cover hl r
  let a : City (V ⊕ Bool) (n+2) := (.inl r,0)
  obtain ⟨x,hx,hv⟩ := uniform_rail_point (by omega) a R hR h4
  have ho := h _ R ht hR h4 a x hv (ht.extreme (by omega) hx hv).1
  obtain ⟨k,hk,hc⟩ := connected_parity_cut_iff.mp (Triangles.cover_of_orientation hR hx hv ho)
  exact connected_parity_cut_iff.mpr ⟨k,hk,hback k hc⟩

/-- Even a theorem confined to extreme half-integral points would give
the unrestricted connected parity-cut condition. -/
theorem parity_cut_of_extreme_orientations
    (h : ∀ (I : Type) [Fintype I] [DecidableEq I], 3 ≤ Fintype.card I →
      ∀ x : I → I → ℝ, x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = m) → HasTourOrientation x) :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (g : E → V × V),
      Paired.Quartic g → (∀ e, (g e).1 ≠ (g e).2) → ConnectedParityCut g := by
  apply (parity_cut_iff_one_orientation 0).mpr
  intro I _ _ _ R ht _ _ a x hv hx
  exact h _ (ht.size (by decide)) x hx (ht.extreme (by decide) hx.1 hv).2

#print axioms Paired.Quartic.two_cycle_cover
#print axioms parity_cut_iff_one_orientation
#print axioms parity_cut_of_extreme_orientations

end RailBridge
