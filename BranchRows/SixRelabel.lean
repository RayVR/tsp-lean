import BranchRows.SixSimple
import BranchRows.Relabel

namespace RailBridge.Branch

open Finset Paired
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

private def hubRootEquiv (u : Hub) : Hub ≃ Hub :=
  Equiv.prodCongr (Equiv.swap u.1 false) (Equiv.swap u.2 0)

private def graphRootEquiv (u : Hub) : B × Hub ≃ B × Hub :=
  Equiv.prodCongr (Equiv.refl B) (hubRootEquiv u)

private def cellRootEquiv (u : Hub) : Cell ≃ Cell :=
  (if u.1 then Equiv.prodComm (Fin 3) (Fin 3) else Equiv.refl Cell).trans
    (Equiv.prodCongr (Equiv.swap u.2 0) (Equiv.swap u.2 0))

private def edgeRootEquiv (u : Hub) :
    (B × Cell) ⊕ E ≃ (B × Cell) ⊕ E :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl B) (cellRootEquiv u)) (Equiv.refl E)

private def rootAssembly (a : B × Hub ≃ E × Bool) (u : Hub) :
    B × Hub ≃ E × Bool :=
  (graphRootEquiv u).symm.trans a

omit [Fintype B] [DecidableEq B] in
private theorem graphRootEquiv_apply (u : Hub) (b : B) :
    graphRootEquiv u (b, u) = (b, (false, 0)) := by
  change (b, (Equiv.swap u.1 false u.1, Equiv.swap u.2 0 u.2)) = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left]

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem rootAssembly_distinct
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1)) (u : Hub) :
    ∀ b : B, Function.Injective
      (fun v : Hub => ((rootAssembly a u) (b, v)).1) := by
  intro b v w h
  apply (hubRootEquiv u).symm.injective
  apply hd b
  exact h

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem rootAssembly_base (u : Hub) :
    baseSix (rootAssembly a u) = baseSix a := by
  funext e
  apply Prod.ext <;> rfl

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
private theorem rootAssembly_cut
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) (u : Hub) :
    ∀ f, PathSubtour.Nonconstant f →
      6 ≤ boundary (baseSix (rootAssembly a u)) f := by
  simpa only [rootAssembly_base u] using hc

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
private theorem graphRoot_relabel (u : Hub) (e : (B × Cell) ⊕ E) :
    graphSix (rootAssembly a u) (edgeRootEquiv u e) =
        ((graphRootEquiv u) (graphSix a e).1,
          (graphRootEquiv u) (graphSix a e).2) ∨
      graphSix (rootAssembly a u) (edgeRootEquiv u e) =
        ((graphRootEquiv u) (graphSix a e).2,
          (graphRootEquiv u) (graphSix a e).1) := by
  rcases e with ⟨b, j⟩ | e
  · rcases u with ⟨c, k⟩
    cases c <;> simp [edgeRootEquiv, cellRootEquiv, graphRootEquiv,
      hubRootEquiv, graphSix, corners]
  · left
    apply Prod.ext <;> simp [edgeRootEquiv, graphRootEquiv, rootAssembly,
      graphSix]

theorem graphSix_rootedPrices
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f)
    (u : B × Hub)
    (hroot : ∀ (c : B × Hub ≃ E × Bool),
      (∀ b : B, Function.Injective (fun v : Hub => (c (b, v)).1)) →
      (∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix c) f) →
      RootedPrices (graphSix c) (u.1, (false, 0))) :
    RootedPrices (graphSix a) u := by
  let c := rootAssembly a u.2
  have hr : RootedPrices (graphSix c) (u.1, (false, 0)) :=
    hroot c (rootAssembly_distinct hd u.2) (rootAssembly_cut hc u.2)
  have hedge (e : (B × Cell) ⊕ E) :
      graphSix a ((edgeRootEquiv u.2).symm e) =
          ((graphRootEquiv u.2).symm (graphSix c e).1,
            (graphRootEquiv u.2).symm (graphSix c e).2) ∨
        graphSix a ((edgeRootEquiv u.2).symm e) =
          ((graphRootEquiv u.2).symm (graphSix c e).2,
            (graphRootEquiv u.2).symm (graphSix c e).1) := by
    dsimp only [c]
    have h := graphRoot_relabel (a := a) u.2 ((edgeRootEquiv u.2).symm e)
    rcases h with h | h
    · left
      apply Prod.ext
      · have h1 := congrArg (fun p => (graphRootEquiv u.2).symm p.1) h
        simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h1.symm
      · have h2 := congrArg (fun p => (graphRootEquiv u.2).symm p.2) h
        simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h2.symm
    · right
      apply Prod.ext
      · have h2 := congrArg (fun p => (graphRootEquiv u.2).symm p.2) h
        simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h2.symm
      · have h1 := congrArg (fun p => (graphRootEquiv u.2).symm p.1) h
        simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h1.symm
  have hrel : RootedPrices (graphSix a)
      ((graphRootEquiv u.2).symm (u.1, (false, 0))) :=
    RootedPrices.relabel (g := graphSix c) (a := graphSix a)
      (graphRootEquiv u.2).symm (edgeRootEquiv u.2).symm hedge hr
  have hrootEq : (graphRootEquiv u.2).symm (u.1, (false, 0)) = u := by
    rw [← graphRootEquiv_apply u.2 u.1]
    exact (graphRootEquiv u.2).symm_apply_apply u
  rwa [hrootEq] at hrel

#print axioms graphSix_rootedPrices

end

end RailBridge.Branch
