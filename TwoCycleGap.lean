import TwoCycleReduction
import FixedLift.Optimal
import FixedLift.Perturb
import ProjectTour

/-!
# A strict gap on two odd cycles

A strict violation at a half-integral optimum on n cities would give one
at a unique half-integral optimum on 2n+4 cities. The half edges follow a
triangle and one other odd cycle. The perturbed metric need not keep the
exact ratio or the zero costs of the matching.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts FundamentalMatch TourHull Insertion

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two-cycle reduction keeps a strict violation after a perturbation
to a strict metric with a unique optimum. -/
theorem two_cycle_optimum_gap (hn : 3 ≤ Fintype.card V) (r : V)
    {x c : V → V → ℝ} {ρ : ℝ}
    (hx : IsLPOptimum c x) (hd : ∀ i j, ∃ m : ℕ, 2 * x i j = m)
    (hz : ∀ i, c i i = 0) (hs : ∀ i j, c i j = c j i)
    (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ z ∈ points r, ρ * objective c x < objective c z) :
    let W := City (V ⊕ Bool) 1
    Fintype.card W = 2 * Fintype.card V + 4 ∧
    ∃ (R : Equiv.Perm ((V ⊕ Bool) × Bool)) (a : W) (y d : W → W → ℝ),
      TriangleAndCycle R ∧ (∀ p, p.1 ≠ (R p).1) ∧ Value a R y ∧
      (∀ i j, ∃ m : ℕ, 2 * y i j = m) ∧ StrictOptimum d y ∧
      ∀ z ∈ points a, ρ * objective d y < objective d z := by
  intro W
  constructor
  · simp [W,City,Fintype.card_sum,Fintype.card_prod]
    omega
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨R,htwo,hR,_,hw⟩ := two_cycle_lift r hx.1 hd
  obtain ⟨y,hy,hv,he,hh,ho⟩ := hw 1 le_rfl
  let a : W := (.inl r,0)
  let π (u : W) := fold r u.1
  have hπ : Function.Surjective π := fun i => ⟨(.inl i,0),rfl⟩
  let w := fun u v => c (π u) (π v)
  have hcost : objective w y = objective c x := ho c hs hz
  have hopt := PairMeanCost.lp_optimum_of_surjective_lift hπ hs hz ht hx hy hcost
  have hg (z) (h : z ∈ points a) : ρ * objective w y < objective w z := by
    obtain ⟨u,hu,hle⟩ := project_point hn π hπ a c hs ht h
    rw [hcost]
    exact (hgap u hu).trans_le hle
  obtain ⟨p,N,hp⟩ := perturb_gap a he hopt (fun _ => hz _) (fun _ _ => hs _ _)
    (fun _ _ _ => ht _ _ _) hg
  exact ⟨R,a,y,_,htwo,hR,hv,hh,hp N le_rfl⟩

#print axioms two_cycle_optimum_gap

end RailBridge.Subdivision
