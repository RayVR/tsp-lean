import CutTransport
import RootConnector
import QuotientRatio
import FourBlockRatio

/-!
# Metric bound for small and line-graph blocks

A tight quotient with a maximum of four children has no obstruction.
A tight quotient with the shore cuts of a spaced triangle graph also has no obstruction.
Each half-integral subtour point with only these tight quotients obeys the metric tour bound.
-/
namespace CutParityLaw

open Finset RailBridge RailBridge.Subdivision FractionalCuts TSPRealTours
  CutParityLaw.Triangles

noncomputable section

section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- The quotient cuts of `x` on `P` equal the cuts of a spaced triangle graph. -/
def IsLineBlock (x : V → V → ℝ) {T : Finset V} (P : Finpartition T) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (R : Equiv.Perm (I × Bool)) (r : I)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (htri : ∀ p, R (R (R p)) = p),
    (∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card) ∧
    3 < Fintype.card I ∧
    Spaced R r ∧
    (∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      (∀ p, f p = true → remote R r p = true) →
      (∃ p q, f p = true ∧ f q = true ∧ ¬ Same R p q) →
      4 ≤ (univ.filter fun i => f (i, false) ≠ f (i, true)).card) ∧
    ∃ η : Child r ≃ P.parts,
      ∀ f : P.parts → Bool,
        2 * FractionalCuts.cutWeight x ((selected P f).biUnion id) =
          ((outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
            (Prod.fst ∘ openPorts R r hR htri (fun _ => Equiv.refl (Fin 4)))
            (f ∘ η) : ℕ) : ℝ)

/-- A block with a maximum of four children or with line-graph cuts has no obstruction. -/
theorem line_block_rule {T : Finset V} (P : Finpartition T)
    (hP : P.parts.card ≤ 4 ∨ IsLineBlock x P)
    {B : Type} [Fintype B] (u : Fin 4 → P.parts × Fin 4)
    (e : B → (P.parts × Fin 4) × (P.parts × Fin 4))
    (hq : QuotientCuts x P u e) : ¬ Obstruction u e := by
  intro hobs
  rcases hP with hsmall | hline
  · have h5 := hobs.five_children
    rw [Fintype.card_coe] at h5
    omega
  · letI : DecidableEq B := Classical.decEq B
    obtain ⟨I, _, _, R, r, hR, htri, h3, hsize, hspace, hstrict, η, hcut⟩ := hline
    have hall : ∀ f : P.parts → Bool,
        outlet (lower e) (Prod.fst ∘ u) f =
          outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
            (Prod.fst ∘ openPorts R r hR htri (fun _ => Equiv.refl (Fin 4))) (f ∘ η) := by
      intro f
      have hreal :
          ((outlet (lower e) (Prod.fst ∘ u) f : ℕ) : ℝ) =
            ((outlet (lower (openWire R r (fun _ => Equiv.refl (Fin 4))))
              (Prod.fst ∘ openPorts R r hR htri (fun _ => Equiv.refl (Fin 4)))
              (f ∘ η) : ℕ) : ℝ) :=
        (hq f).trans (hcut f)
      exact_mod_cast hreal
    obtain ⟨σ, hconn⟩ := transfer_cuts R r hR htri h3 η u e
      hobs.incidence hobs.regular hall
      (fun ρ => root_connector R r hR htri h3 hsize hspace hstrict ρ)
    exact hobs.failure σ hconn

end

section

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {x : V → V → ℝ}

/-- Small blocks and line-graph blocks give the metric tour bound for each finite order. -/
theorem line_block_ratio (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hb : ∀ {T : Finset V} (P : Finpartition T), TightQuotient x P →
      P.parts.card ≤ 4 ∨ IsLineBlock x P)
    (r : V) (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (4 / 3 - 2 / (3 * Fintype.card V)) * objective c x :=
  quotient_ratio hx hh
    (fun {_} P hP {_} _ u e hq => line_block_rule P (hb P hP) u e hq)
    r c hsym hz ht

end

#print axioms line_block_rule
#print axioms line_block_ratio

end
end CutParityLaw
