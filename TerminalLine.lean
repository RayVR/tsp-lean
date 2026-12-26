import RootConnector
import CutTransport
import TerminalSubstitution
import RootSize
import CubicCutCount

/-!
# Corner-zero rules on open line graphs of cubic graphs

An open triangle graph with the dart cut limit and more than three labels has a rule at corner zero.
The graph can have a triangle or a square at the root.
A permutation of the root ports preserves the rule for equal shore cuts.
Each family of child shores in the open graph gives a `Terminal` graph.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

/-- An open triangle graph with the cut limit and more than three labels has a rule at corner zero. -/
theorem root_uniform {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (hsize : 3 < Fintype.card I)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    HasRule (openPorts R r hR htri ρ) (openWire R r ρ) 0 := by
  haveI : Nonempty (Child r) := by
    by_contra h
    have hall : (univ : Finset I) ⊆ {r} := by
      intro i _
      by_contra hir
      exact h ⟨⟨i, by simpa using hir⟩⟩
    have hcard := card_le_card hall
    simp only [card_univ, card_singleton] at hcard
    omega
  obtain ⟨k, hk, D, hd, hfreq⟩ :=
    exists_matching_cover R hR (four_of_min_cut htri h3 (by decide)) htri
  obtain ⟨Ω, hΩ, μ, a, t, S, hr⟩ :=
    root_parity_rule R r hR htri h3 hsize hk hd hfreq 0 Prod.snd
      (fun _ => rfl) (fun _ => rfl)
      (fun i _ => sum_eq_zero fun j _ => separate_sign (hd j) r 0 i
        (distinct_marks hR htri h3 hsize hd j i) (fun h => (h rfl).elim)) ρ
  letI : Fintype Ω := hΩ
  exact hr.rule

/-- A port permutation preserves law A for equal shore cuts. -/
theorem transfer_uniform {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (hsize : 3 < Fintype.card I)
    (η : Child r ≃ J)
    (u : Fin 4 → J × Fin 4) (e : B → (J × Fin 4) × (J × Fin 4))
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hall : ∀ f : J → Bool,
      outlet (lower e) (Prod.fst ∘ u) f =
        outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
          (Prod.fst ∘ openPorts R r hR htri (fun _ => Equiv.refl (Fin 4))) (f ∘ η)) :
    ∃ σ : Equiv.Perm (Fin 4), HasRule (u ∘ σ) e 0 := by
  obtain ⟨σ, hσ⟩ := transfer_cuts R r hR htri h3 η u e hu hreg hall
  exact ⟨σ, hσ 0 (fun ρ => root_uniform R r hR htri h3 hsize ρ)⟩

/-- Each family of child shores in the open triangle graph gives a `Terminal` graph. -/
theorem root_terminal {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (r : I)
    {V E : Child r → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (hsize : 3 < Fintype.card I)
    (ρ : Child r → Equiv.Perm (Fin 4))
    (hs : ∀ i, Shore (g i) (a i)) :
    Terminal (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR htri ρ) := by
  obtain ⟨Ω, hΩ, μ, r₀, t, m, hr⟩ := root_uniform R r hR htri h3 hsize ρ
  letI : Fintype Ω := hΩ
  exact hr.terminal hs

/-- Equal shore cuts and child shores give a `Terminal` graph after one permutation of the root ports. -/
theorem transfer_terminal {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (R : Equiv.Perm (I × Bool)) (r : I)
    {V E : J → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card)
    (hsize : 3 < Fintype.card I)
    (η : Child r ≃ J)
    (u : Fin 4 → J × Fin 4) (e : B → (J × Fin 4) × (J × Fin 4))
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hall : ∀ f : J → Bool,
      outlet (lower e) (Prod.fst ∘ u) f =
        outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
          (Prod.fst ∘ openPorts R r hR htri (fun _ => Equiv.refl (Fin 4))) (f ∘ η))
    (hs : ∀ i, Shore (g i) (a i)) :
    ∃ σ : Equiv.Perm (Fin 4), Terminal (join g a e) (locate a ∘ (u ∘ σ)) := by
  obtain ⟨σ, Ω, hΩ, μ, r₀, t, m, hr⟩ :=
    transfer_uniform R r hR htri h3 hsize η u e hu hreg hall
  letI : Fintype Ω := hΩ
  exact ⟨σ, hr.terminal hs⟩

/-- An open cubic graph with the vertex cut limit has a rule at corner zero. -/
theorem cubic_uniform {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : W → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : W, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    HasRule (openPorts R r hR hR3 ρ) (openWire R r ρ) 0 :=
  root_uniform R r hR hR3 (cubic_block_cuts d R he ht hsame h3g)
    (by have := five_le_edge_card_of_cut h3g r; omega) ρ

/-- The cut counts of the cubic graph suffice for law A. -/
theorem cubic_transfer_uniform {W J B : Type} [Fintype W] [Fintype J] [Fintype B]
    [DecidableEq W] [DecidableEq J] [DecidableEq B]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 3)
    (h3g : ∀ z : W → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : W, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet)
    (η : Child r ≃ J)
    (u : Fin 4 → J × Fin 4) (e : B → (J × Fin 4) × (J × Fin 4))
    (hu : Function.Bijective (pinList u e))
    (hreg : RegularShore (lower e) (Prod.fst ∘ u))
    (hcut : ∀ f : J → Bool,
      outlet (lower e) (Prod.fst ∘ u) f =
        2 * (univ.filter fun v : W =>
          (∃ e₀ : ↥G.edgeSet, v ∈ e₀.1 ∧ edgeColor r (f ∘ η) e₀ = false) ∧
          (∃ e₀ : ↥G.edgeSet, v ∈ e₀.1 ∧ edgeColor r (f ∘ η) e₀ = true)).card) :
    ∃ σ : Equiv.Perm (Fin 4), HasRule (u ∘ σ) e 0 := by
  obtain ⟨d, R, he, ht, hR, hR3, _, hsame⟩ := exists_cubic_darts hg
  refine transfer_uniform R r hR hR3 (cubic_block_cuts d R he ht hsame h3g)
    (by have := five_le_edge_card_of_cut h3g r; omega) η u e hu hreg ?_
  intro f
  rw [hcut f, cubic_outlet_eq d R he ht hR hR3 hsame r (f ∘ η)]

/-- Each family of child shores in an open cubic graph with the vertex cut limit gives a `Terminal` graph. -/
theorem cubic_terminal {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : W → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : W, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet)
    (ρ : Child r → Equiv.Perm (Fin 4))
    {V E : Child r → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    (hs : ∀ i, Shore (g i) (a i)) :
    Terminal (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR hR3 ρ) :=
  root_terminal R r hR hR3 (cubic_block_cuts d R he ht hsame h3g)
    (by have := five_le_edge_card_of_cut h3g r; omega) ρ hs

#print axioms root_uniform
#print axioms transfer_uniform
#print axioms root_terminal
#print axioms transfer_terminal
#print axioms cubic_uniform
#print axioms cubic_transfer_uniform
#print axioms cubic_terminal

end
end CutParityLaw.Triangles
