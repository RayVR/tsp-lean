import FundamentalTable
import MatchSwitch
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# Copies of integral edge multiplicities

Each edge copy has two Boolean copies. The external matching exchanges its
two city ends and preserves the Boolean copy.
-/

namespace FundamentalMatch

open Finset FractionalCuts
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The copies of edges incident with one city. -/
abbrev Port (m : V → V → ℕ) (v : V) := Σ w : V, Fin (m v w)

/-- Two copies of each incident edge copy. -/
abbrev Node (m : V → V → ℕ) := Σ v : V, Port m v × Bool

/-- The city that contains a node. -/
def city {m : V → V → ℕ} (p : Node m) : V := p.1

/-- The external partner of a node. -/
def across {m : V → V → ℕ} (hsym : ∀ v w, m v w = m w v)
    (p : Node m) : Node m :=
  ⟨p.2.1.1, ⟨p.1, Fin.cast (hsym p.1 p.2.1.1) p.2.1.2⟩, p.2.2⟩

omit [DecidableEq V] in
/-- The number of ports equals the integral row sum. -/
theorem card_port {m : V → V → ℕ} {d : ℕ}
    (hrow : ∀ v, ∑ w, m v w = 2 * d) (v : V) :
    Fintype.card (Port m v) = 2 * d := by
  rw [Fintype.card_sigma]
  simpa using hrow v

omit [DecidableEq V] in
/-- Each city fiber has four times the denominator many nodes. -/
theorem card_fiber {m : V → V → ℕ} {d : ℕ}
    (hrow : ∀ v, ∑ w, m v w = 2 * d) (v : V) :
    Fintype.card (Port m v × Bool) = 4 * d := by
  rw [Fintype.card_prod, card_port hrow v]
  simp
  omega

omit [DecidableEq V] in
/-- Each city contains a node when the denominator is positive. -/
theorem city_surjective {m : V → V → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hrow : ∀ v, ∑ w, m v w = 2 * d) :
    Function.Surjective (city : Node m → V) := by
  intro v
  have hp : 0 < Fintype.card (Port m v) := by rw [card_port hrow v]; omega
  let p : Port m v := Classical.choice (Fintype.card_pos_iff.mp hp)
  exact ⟨⟨v, p, false⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- The external partner map is an involution. -/
theorem across_involutive {m : V → V → ℕ}
    (hsym : ∀ v w, m v w = m w v) : Function.Involutive (across hsym) := by
  intro p
  rcases p with ⟨v, ⟨w, i⟩, b⟩
  change (⟨v, ⟨⟨w, Fin.cast (hsym w v) (Fin.cast (hsym v w) i)⟩, b⟩⟩ : Node m) =
    ⟨v, ⟨⟨w, i⟩, b⟩⟩
  have hi : Fin.cast (hsym w v) (Fin.cast (hsym v w) i) = i := by
    apply Fin.eq_of_val_eq
    rfl
  rw [hi]

omit [Fintype V] [DecidableEq V] in
/-- A zero diagonal makes the external partner map fixed-point-free. -/
theorem across_ne {m : V → V → ℕ} (hsym : ∀ v w, m v w = m w v)
    (hdiag : ∀ v, m v v = 0) (p : Node m) : across hsym p ≠ p := by
  intro h
  have hcity := congrArg Sigma.fst h
  change p.2.1.1 = p.1 at hcity
  rcases p with ⟨v, ⟨w, i⟩, b⟩
  simp only at hcity
  subst w
  rw [hdiag v] at i
  exact Fin.elim0 i

omit [Fintype V] [DecidableEq V] in
/-- Symmetry and a zero diagonal make the external partner a perfect matching. -/
theorem across_matching {m : V → V → ℕ} (hsym : ∀ v w, m v w = m w v)
    (hdiag : ∀ v, m v v = 0) : IsMatching (across hsym) :=
  ⟨across_involutive hsym, across_ne hsym hdiag⟩

omit [DecidableEq V] in
/-- The external matching has one edge for each integral edge copy and Boolean copy. -/
theorem across_objective {m : V → V → ℕ} {d : ℕ}
    (hd : 1 ≤ d) (hsym : ∀ v w, m v w = m w v)
    {x : V → V → ℝ} (hmx : ∀ v w, (m v w : ℝ) = d * x v w)
    (c : V → V → ℝ) :
    (1 / (2 * (d : ℝ))) * (∑ p : Node m, c p.1 (across hsym p).1) / 2 =
      objective c x := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [across]
  rw [Fintype.sum_sigma]
  simp only [Prod.fst, Sigma.fst]
  have hport (v : V) :
      ∑ p : Port m v × Bool, c v p.1.1 =
        2 * ∑ w, (m v w : ℝ) * c v w := by
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    simp only [Fintype.sum_bool, Prod.fst, Sigma.fst]
    calc
      (∑ w, ∑ _ : Fin (m v w), (c v w + c v w)) =
          ∑ w, (m v w : ℝ) * (2 * c v w) := by
            apply Finset.sum_congr rfl
            intro w _
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
      _ = 2 * ∑ w, (m v w : ℝ) * c v w := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
  simp_rw [hport]
  rw [← Finset.mul_sum]
  let A := ∑ v, ∑ w, c v w * x v w
  have hsum : (∑ v, ∑ w, (m v w : ℝ) * c v w) = d * A := by
    dsimp only [A]
    simp_rw [hmx]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hsum]
  unfold objective
  change 1 / (2 * (d : ℝ)) * (2 * ((d : ℝ) * A)) / 2 = 1 / 2 * A
  field_simp [hdR]
  ring

#print axioms card_port
#print axioms card_fiber
#print axioms city_surjective
#print axioms across_involutive
#print axioms across_ne
#print axioms across_matching
#print axioms across_objective

end

end FundamentalMatch
