import SymmetricLayers
import UniformLayers
import PathValues

/-!
# Symmetric Layer Family

A directed balanced gap gives symmetric metric instances of unbounded size.
The Sherali–Adams and sum-of-squares witnesses agree on the first moments.
-/

namespace SymmetricFamily

open Finset TSPRealTours
open DirectedGap SymmetricLayers

noncomputable section

private theorem objective_pull_eq {E : Type} [Fintype E] [DecidableEq E]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) (σ π : Equiv.Perm E)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (j : ℕ)
    (b : (E × Fin L) → (E × Fin L) → ℝ)
    (hsym : ∀ u v, b u v = b v u) :
    StandardSA.objective b (fun u v =>
      pull (arcMoment (fun S => layered σ π S) μ j) {(u,v)}) =
      ∑ u, ∑ v, b u v * arcMoment (fun S => layered σ π S) μ j {(u,v)} := by
  unfold StandardSA.objective
  simp_rw [pull_singleton_eq_add hL σ π μ j, mul_add, sum_add_distrib]
  have hswap :
      (∑ u, ∑ v, b u v * arcMoment (fun S => layered σ π S) μ j {(v,u)}) =
        ∑ u, ∑ v, b u v * arcMoment (fun S => layered σ π S) μ j {(u,v)} := by
    rw [sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [hsym]
  rw [hswap]
  ring

/-- A balanced directed gap gives one symmetric family for all relaxation orders. -/
theorem exists_family {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : V → V → ℝ) (h0 : ∀ u, c u u = 0)
    (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (hsym : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (x : V → V → ℝ) (hx : ATbal 1 x)
    (hgap : ∀ a l, IsTour a l →
      ρ * (∑ u, ∑ v, c u v * x u v) < pathCost c a l a) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ,
      ∃ (W : Type) (_ : Fintype W) (_ : LinearOrder W) (b : W → W → ℝ),
        N ≤ Fintype.card W ∧ Nontrivial W ∧
        (∀ u, b u u = 0) ∧
        (∀ u v, u ≠ v → 1 ≤ b u v) ∧
        (∀ u v, b u v = b v u) ∧
        (∀ u v w, b u w ≤ b u v + b v w) ∧
        ∀ t r : ℕ, 2 ≤ r → K*t ≤ Fintype.card W → K*r^2 ≤ Fintype.card W →
          ∃ y z,
            StandardSA.Feasible t y ∧ StandardSOS.Feasible r z ∧
            (∀ e, y {e} = z {e}) ∧
            0 < (∑ e : StandardSA.Edge W, b e.val.1 e.val.2 * y {e}) ∧
            ∀ a l, IsTour a l →
              ρ * (∑ e : StandardSA.Edge W, b e.val.1 e.val.2 * y {e}) <
                pathCost b a l a := by
  obtain ⟨E,iE,dE,nE,s,B,A,σ,π,hs,hB,hA,hfamily⟩ :=
    copy_family hρ c h0 h1 htri x hx hgap
  let K := Fintype.card E * B
  have hK : 1 ≤ K := by
    dsimp [K]
    exact Nat.mul_pos Fintype.card_pos (by omega)
  refine ⟨K,hK,?_⟩
  intro N
  let L := N + 3
  let W := E × Fin L
  letI : NeZero L := ⟨by omega⟩
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  letI : LinearOrder W := LinearOrder.lift' eW eW.injective
  let p : W → V := fun u => s u.1
  let b : W → W → ℝ := DirectedProjection.cost p c ((A:ℝ) * Fintype.card W)
  have hL : 3 ≤ L := by simp [L]
  obtain ⟨hb0,hb1,hbtri,horders⟩ := hfamily L hL
  have hbsymm : ∀ u v, b u v = b v u := by
    intro u v
    unfold b DirectedProjection.cost p
    rw [hsym]
    by_cases h : u = v
    · simp [h]
    · simp [h,Ne.symm h]
  have hcard : N ≤ Fintype.card W := by
    rw [Fintype.card_prod,Fintype.card_fin]
    have hE : 1 ≤ Fintype.card E := Fintype.card_pos
    dsimp [L]
    nlinarith
  let e : E := Classical.choice nE
  have hpair : (e,(0 : Fin L)) ≠ (e,(1 : Fin L)) := by
    intro h
    have hv := congrArg (fun u : W => u.2.val) h
    simp at hv
  letI : Nontrivial W := ⟨⟨(e,0),(e,1),hpair⟩⟩
  refine ⟨W,inferInstance,inferInstance,b,hcard,inferInstance,hb0,hb1,hbsymm,hbtri,?_⟩
  intro t r hr ht hrank
  have ht' : Fintype.card E * B * t ≤ Fintype.card (E × Fin L) := by
    simpa [K,W] using ht
  have hrank' : Fintype.card E * B * (r - 1 + 1)^2 ≤
      Fintype.card (E × Fin L) := by
    simpa [K,W,Nat.sub_add_cancel (by omega : 1 ≤ r)] using hrank
  have hbudget := order_budget (E := E) (d := r-1) hB ht' hrank'
  obtain ⟨μ,F,hμ,hμpos,hsa,hsos,hFpos,hvalue,hbest⟩ :=
    horders t (r-1) hbudget.1 hbudget.2
  have hy0 := standardSA_of_directedSA hL σ π μ hsa
  have hz0 := standardSOS_of_directedSOS hL σ π μ (by omega : 1 ≤ r-1)
    (by omega : 1 ≤ r) (by omega) hsos
  have hst0 := signed_of_directedSA hL σ π μ hsa
  have hpull0 := objective_pull_eq hL σ π μ (t+1) b hbsymm
  have hvalue0 : (∑ u, ∑ v, b u v *
      arcMoment (fun S => layered σ π S) μ (t+1) {(u,v)}) = F := by
    simpa [b,p,W] using hvalue (t+1) (by omega)
  have hbest0 : ∀ a l, IsTour a l → ρ * F < pathCost b a l a := by
    simpa [b,p,W] using hbest
  have hdeq : (instDecidableEqProd : DecidableEq W) =
      LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [hdeq] at hy0 hz0 hst0 hpull0 hvalue0
  letI : DecidableEq W := LinearOrder.toDecidableEq
  let mt := arcMoment (fun S => layered σ π S) μ (t+1)
  let mr := arcMoment (fun S => layered σ π S) μ (2*((r-1)+1))
  let st := pull mt
  let sr := pull mr
  let y := StandardSA.ofOrdered t st
  let z := StandardSOS.ofOrdered r sr
  have hy : StandardSA.Feasible t y := by
    simpa [y,st,mt] using hy0
  have hz : StandardSOS.Feasible r z := by
    simpa [z,sr,mr] using hz0
  have hyz : ∀ e : StandardSA.Edge W, y {e} = z {e} := by
    intro edge
    unfold y z StandardSA.ofOrdered StandardSOS.ofOrdered
    rw [if_pos (by simp),if_pos (by simp; omega)]
    unfold st sr pull mt mr arcMoment
    simp only [image_singleton,card_singleton]
    rw [if_pos (by omega),if_pos (by omega)]
  have hst' : LiftedSubtour.Signed t st := by
    simpa [st,mt] using hst0
  have hobj : (∑ edge : StandardSA.Edge W, b edge.val.1 edge.val.2 * y {edge}) = F := by
    rw [← PathSystems.unordered_objective b hbsymm y]
    dsimp [y]
    rw [StandardSA.objective_ofOrdered hst' b]
    dsimp [st,mt]
    rw [hpull0]
    exact hvalue0
  refine ⟨y,z,hy,hz,hyz,?_,?_⟩
  · rw [hobj]
    exact hFpos
  · intro a l htour
    rw [hobj]
    exact hbest0 a l htour

#print axioms exists_family

end

end SymmetricFamily
