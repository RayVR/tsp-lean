import FixedLift.Ratio
import InflationSharp

/-!
# Exact ratios with a specified denominator

A strict gap at a half-integral optimum gives each lower ratio above one
at an optimum of any specified positive even denominator.
The denominator restriction survives all exact copies of the cities.
-/

namespace FundamentalMatch

open Finset FractionalCuts CutObjectives PairMeanCost TourHull
noncomputable section

theorem exact_ratio {ρ : ℝ} (hρ : 1 < ρ) (hhi : ρ < 4 / 3)
    {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (R : W) (y p : W → W → ℝ),
      3 ≤ Fintype.card W ∧ StrictOptimum p y ∧ NatScaled d y ∧
      (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (π : W → V), Circles d π R y) ∧
      (∃ i j, y i j = 1 / d) ∧
      0 < objective p y ∧
      (∀ t ∈ points R, ρ * objective p y ≤ objective p t) ∧
      (∃ t ∈ points R, ρ * objective p y = objective p t) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ (U : Type) [Fintype U] [DecidableEq U] (π : U → W),
        Function.Surjective π → ∀ k : ℕ, 0 < k →
        let c' := fun u v ↦ p (π u) (π v)
        ((∃ z : U → U → ℝ, IsLPOptimum c' z ∧ NatScaled k z) ↔ d ∣ k) ∧
        (¬ d ∣ k → ∀ z : U → U → ℝ, SubtourFeasible z → NatScaled k z →
          objective p y + γ / k ≤ objective c' z) := by
  obtain ⟨V,hV,eV,hn,r,x,c,hx,hhalf,hs,hc,ht,hgap⟩ := RailBridge.exists_rail_limit hhi
  have htwo : NatScaled 2 x := by simpa [NatScaled] using hhalf
  have hg : NatScaled d x := htwo.of_dvd (even_iff_two_dvd.mp heven)
  obtain ⟨W,hW,eW,π,R,y,_,h,_,_,hopt⟩ := lift_gap hd hn r hx.1 hg hc hs ht hgap
  obtain ⟨_,q,N,hq⟩ := hopt hx
  obtain ⟨hstrict,hhigh⟩ := hq N le_rfl
  have hn' : 3 ≤ Fintype.card W :=
    hn.trans (Fintype.card_le_of_surjective π h.onto)
  obtain ⟨M,H,L,_,_,_,_,hML,hHL,_,_,_,_,htour,_,htab⟩ := h.matchings
  have hlight : y R (L R) = 1 / d := by
    rw [htab,table_L _ hML hHL]
  obtain ⟨p,hp,hpos,hlower,heq⟩ := hstrict.realize hρ R ⟨_,htour⟩ hhigh
  exact ⟨W,hW,eW,R,y,p,hn',hp,h.grid,⟨V,hV,eV,π,h⟩,⟨R,L R,hlight⟩,hpos,hlower,heq,
    hp.denominators hn' (by omega) h.grid hlight⟩

#print axioms exact_ratio

end
end FundamentalMatch
