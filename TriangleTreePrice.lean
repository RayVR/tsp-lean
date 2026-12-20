import PortTrees
import TriangleEnds
import FactorCuts

/-!
# Price bound for two trees in a triangle cover

A port charge gives two disjoint edge sets in a marked matching.
Each selected port uses the incident dart with the minimum weight.
This set connects the parity factor and its complement.
-/

namespace CutParityLaw.Triangles
open Finset RailBridge RailBridge.Subdivision

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3*k) → Finset I}

omit [Nonempty I] in
private theorem odd_portDegree
    (htri : ∀ p, R (R (R p)) = p) {B : Finset I} (hd : Matching R B)
    (o : I → Bool) (p : I × Bool) :
    (portDegree R (univ.filter fun q => oddBit R B o q = true) p : ZMod 2) =
      if p.1 ∈ B then 0 else 1 := by
  have hsymm : R.symm p = R (R p) := (Equiv.symm_apply_eq R).mpr (htri p).symm
  have hpair := odd_pair htri hd o p
  simp only [portDegree, hsymm, mem_filter, mem_univ, true_and]
  by_cases hp : p.1 ∈ B
  · have heq : oddBit R B o p = oddBit R B o (R (R p)) :=
      not_ne_iff.mp (mt hpair.mp (not_not.mpr hp))
    rw [heq, if_pos hp]
    cases oddBit R B o (R (R p)) <;> decide
  · have hne : oddBit R B o p ≠ oddBit R B o (R (R p)) := hpair.mpr hp
    rw [if_neg hp]
    cases h1 : oddBit R B o p <;> cases h2 : oddBit R B o (R (R p)) <;> simp_all

/-- One repair set connects a parity factor and its complement and obeys the charge bound. -/
theorem triangle_two_trees
    (htri : ∀ p, R (R (R p)) = p) (hd : ∀ j, Matching R (D j))
    (j₀ : Fin (3*k))
    (hf : Ports.Frame univ (mark R (D j₀)) (fun p => (p.1, !p.2))
      (fun j => univ.filter fun p : I × Bool => p.1 ∈ D j))
    {r : I × Bool} {a : I × Bool → ℕ}
    (ha : Ports.Charge univ (mark R (D j₀)) (fun p => (p.1, !p.2))
      (fun j => univ.filter fun p : I × Bool => p.1 ∈ D j) r a) (j : Fin (3*k))
    (w : I × Bool → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ S H, (∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D j then 0 else 1) ∧
      Connected (edge R) (S ∪ H) ∧ Connected (edge R) (Sᶜ ∪ H) ∧
      2 * (∑ e ∈ H, w e) ≤ ∑ p ∈ univ.filter (fun p : I × Bool => p.1 ∈ D j),
        (a p : ℝ) * min (w p) (w (R (R p))) := by
  classical
  let c : I × Bool → ℝ := fun p => min (w p) (w (R (R p)))
  obtain ⟨F, hdis, _, htree, hcost⟩ :=
    Ports.Charge.two_trees hf ha j c (fun p => le_min (hw p) (hw (R (R p))))
  let pick : I × Bool → I × Bool := fun p => if w p ≤ w (R (R p)) then p else R (R p)
  have hpick_w (p : I × Bool) : w (pick p) = c p := by
    dsimp only [pick, c]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  let H : Finset (I × Bool) := (F false ∪ F true).image pick
  have hh (d : Bool) (p : I × Bool) (hp : p ∈ F d) : p ∈ H ∨ R (R p) ∈ H := by
    have hmem : pick p ∈ H := by
      refine mem_image_of_mem pick ?_
      cases d
      · exact mem_union_left _ hp
      · exact mem_union_right _ hp
    dsimp only [pick] at hmem
    split_ifs at hmem
    · exact Or.inl hmem
    · exact Or.inr hmem
  obtain ⟨o, hconn₁, hconn₂⟩ :=
    connect_ends htri (hd j) hdis
      (fun d f hfv hft => htree d f hfv (fun p hp => hft p (by simpa using hp))) H hh
  refine ⟨univ.filter fun p => oddBit R (D j) o p = true, H,
    odd_portDegree htri (hd j) o, hconn₁, hconn₂, ?_⟩
  have hH : ∑ e ∈ H, w e ≤ ∑ d : Bool, ∑ p ∈ F d, c p := by
    calc
      ∑ e ∈ H, w e ≤ ∑ p ∈ F false ∪ F true, w (pick p) :=
        sum_image_le_of_nonneg fun _ _ => hw _
      _ = (∑ p ∈ F false, c p) + ∑ p ∈ F true, c p := by
        rw [sum_union hdis]
        simp_rw [hpick_w]
      _ = ∑ d : Bool, ∑ p ∈ F d, c p := by
        rw [Fintype.sum_bool, add_comm]
  linarith

#print axioms triangle_two_trees

end CutParityLaw.Triangles
