import MatchingLift
import PrismHidden
import SquareRelabel
import StandardSOS

/-!
Each finite set of cities can have its own labels and vertex potentials.
The two standard systems use the same costs and the same unordered edges.
-/

namespace PrismHierarchy
open Finset StandardSA SAPrismGauge

variable {V : Type} [Fintype V] [LinearOrder V]

/-- The lowest fractional value is attained if and only if the level is below the odd prism threshold. -/
theorem sa_threshold {k : ℕ} (hk : 1 ≤ k)
    (e : V ≃ Fin (2*k+1) × Bool) (p : V → ℝ) (c : V → V → ℝ)
    (hc : ∀ u v, u ≠ v → c u v = CombGap.cost (e u) (e v) + p u + p v)
    (t : ℕ) :
    let b := 4 * ((2*k+1 : ℕ) : ℝ) + 2 * ∑ u, p u
    (∀ y, Feasible t y → b ≤ objective c (projection y)) ∧
    ((∃ y, Feasible t y ∧ objective c (projection y) = b) ↔ t < k) := by
  intro b
  letI := PrismAlgorithm.cityOrder (2*k+1)
  letI : Nontrivial (Fin (2*k+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have ho : Odd (Fintype.card (Fin (2*k+1))) := ⟨k,Fintype.card_fin _⟩
  have hp (y : Finset (Edge V) → ℝ) (hy : Feasible t y) :
      ∃ m : Finset ((Fin (2*k+1) × Bool) × (Fin (2*k+1) × Bool)) → ℝ,
        LiftedSubtour.Signed t m ∧ objective c (projection y) =
          FractionalCuts.objective CombGap.cost (fun u v => m {(u,v)}) + 2 * ∑ u, p u := by
    let z := SALifting.orderedMoment y
    have hz : LiftedSubtour.Signed t z := SALifting.to_signed hy
    let base := fun u v => CombGap.cost (e u) (e v)
    refine ⟨_, signed_comap e.symm hz, ?_⟩
    have hb : objective base (fun u v => z {(u,v)}) =
        FractionalCuts.objective CombGap.cost
          (fun u v => pullMoment e.symm z {(u,v)}) := by
      simpa only [base,objective,FractionalCuts.objective,pullMoment_singleton,
        Equiv.apply_symm_apply] using
        (objective_comap e.symm base (fun u v => z {(u,v)})).symm
    rw [← SALifting.objective_orderedMoment y c, objective_gauge hz.projection p hc, hb]
  constructor
  · intro y hy
    obtain ⟨m,hm,hv⟩ := hp y hy
    rw [hv]
    exact add_le_add_right (by simpa only [Fintype.card_fin] using CombGap.lp_lower hm.projection) _
  · constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨m,hm,hv⟩ := hp y hy
      have h := (PrismForest.signed_threshold ho t).mp
        ⟨m,hm,by rw [Fintype.card_fin]; exact (add_right_cancel (hv.symm.trans he)).le⟩
      rw [Fintype.card_fin] at h
      omega
    · intro ht
      simpa only [b,Fintype.card_fin] using
        (standard_gap (Fintype.card_fin _) ht e p c (by
          intro u v h
          simpa [CombGap.cost] using hc u v h)).2

/-- Three columns for each odd matching vertex give a standard sum-of-squares witness. -/
theorem squares {k d r q : ℕ}
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hb : r ≤ d+1) (hk : 2*(d+1) ≤ k) (hq : q = (2*k+1)*3)
    (e : V ≃ Fin q × Bool) (p : V → ℝ) (c : V → V → ℝ)
    (hc : ∀ u v, u ≠ v → c u v = CombGap.cost (e u) (e v) + p u + p v) :
    ∃ y, StandardSOS.Feasible r y ∧
      objective c (projection y) = 4 * (q : ℝ) + 2 * ∑ u, p u := by
  let I := Fin (2*k+1)
  letI : DecidableEq I := LinearOrder.toDecidableEq
  have hcol : Fintype.card (PrismDetour.Col I) = q := by
    simp [PrismDetour.Col,I,hq]
  let f : Fin q ≃ PrismDetour.Col I :=
    Fintype.equivOfCardEq ((Fintype.card_fin q).trans hcol.symm)
  let a : V ≃ PrismDetour.City I := e.trans (f.prodCongr (Equiv.refl Bool))
  have ha : ∀ u v, u ≠ v → c u v = CombGap.cost (a u) (a v) + p u + p v := by
    intro u v h
    simpa [a,CombGap.cost] using hc u v h
  obtain ⟨m,hm,hv⟩ := MatchingLift.exists_sos (I := I) (Fintype.card_fin _) hk
  have h := SquareRelabel.subtourSOS_comap a hm
  refine ⟨_, StandardSOS.of_subtourSOS hd hr hb h, ?_⟩
  rw [StandardSOS.objective_ofOrdered hr h]
  have hobj := SquareRelabel.objective_comap_gauge a hm CombGap.cost c p ha
  rw [hv,hcol] at hobj
  exact hobj

#print axioms sa_threshold
#print axioms squares

end PrismHierarchy
