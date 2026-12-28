import SquareSwitch.Walks
import TurnMix.Changes
import PortLoadTours

/-!
# A fixed list of tours for arbitrary visits

The switches are in the graph after contraction. The prescribed visits
can follow other circuits. Each path can have length zero.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap Subdivision Subdivision.LineCore Chords
open TSPRealTours RailMixture FractionalCuts
open scoped Classical

variable {I T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype T] [DecidableEq T]
    {R : Equiv.Perm (I × Bool)}

namespace Switches

variable (s : Switches (edge R) T)

def portLimit (Z : Finset (I × Bool)) (p : I × Bool) (n : ℕ) :=
  if p ∈ Z then 6*n else 8*n

theorem rows (hR : ∀ p, p.1 ≠ (R p).1) (hg : Quartic (edge R)) (hw : s.WideRows)
    (Z : Finset (I × Bool)) (hz : Z.card ≤ 4) :
    let n := Fintype.card (Finset T)
    ∃ f : Fin (3*(4*n)) → I × Bool → ℕ,
      SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2*(4*n)) ∧
      ∀ p, (∑ j, f j p) ≤ portLimit Z p n := by
  intro n
  obtain ⟨f,he,hc,hu,hb,ht⟩ := s.spare hg hw Z hz
  obtain ⟨hf,ho⟩ := split_of_turns (m := 4*n) hR he hc hu
    (fun e => (hb e).trans (by split <;> unfold n <;> omega))
    (fun v => ht v _ _ (rotation_pair hR v).1 (rotation_pair hR v).2.1 (rotation_pair hR v).2.2)
  exact ⟨f,hf,ho,hb⟩

/-- On a single circuit the same sets of changes work for all prices
and every choice of the columns. -/
theorem common_changes (hR : ∀ p, p.1 ≠ (R p).1) (hg : Quartic (edge R)) (hw : s.WideRows)
    (Z : Finset (I × Bool)) (hz : Z.card ≤ 4) (hr : Single R) :
    let n := Fintype.card (Finset T)
    ∃ D : Fin (3*(4*n)) → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 2*(4*n)) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ ∑ p, portLimit Z p n * w p := by
  intro n
  obtain ⟨f,hf,ho,hb⟩ := s.rows hR hg hw Z hz
  exact changes_with_load hR hf ho hb hr

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

/-- One list of tours for all symmetric metrics, with a saving on the
four specified cap edges. -/
theorem tours (hR : ∀ p, p.1 ≠ (R p).1) (hg : Quartic (edge R)) (hw : s.WideRows)
    (Z : Finset (I × Bool)) (hz : Z.card ≤ 4)
    (r : V) (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    let n := Fintype.card (Finset T)
    ∃ l : Fin (3*(4*n)) → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) + 2 * n * (∑ p ∈ Z, c (portCity r L p)
          (portCity r L (R p))) ≤ 16 * n * objective c x := by
  intro n
  obtain ⟨f,hf,ht,hb⟩ := s.rows hR hg hw Z hz
  have he (j p) : portBit R (f j) p = portBit R (f j) (p.1,false) := by
    obtain ⟨i,b⟩ := p
    cases b
    · rfl
    exact (hf.bits hR j i).symm
  obtain ⟨l,hl,hcost⟩ := port_load_tours (k := 4*n) r hcover hL
    (Fintype.card_fin _) he (fun i => (ht i).ge) hf.2.2.1 hb
  refine ⟨l,hl,fun c hs hz hc htri => ?_⟩
  apply (add_le_add_right (hcost c hs hz hc htri) _).trans
  rw [hv c hs]
  let w (p) := c (portCity r L p) (portCity r L (R p))
  have heq : (∑ p, (portLimit Z p n : ℝ) * w p) + 2*n * (∑ p ∈ Z, w p) =
      8*n * portSum r L R c := by
    rw [show (∑ p ∈ Z, w p) = ∑ p, if p ∈ Z then w p else 0 by simp,
      mul_sum,← sum_add_distrib,portSum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p ∈ Z <;> simp [portLimit,h,w]
    ring
  rw [add_assoc,heq]
  push_cast
  exact le_of_eq (by ring)

#print axioms tours
#print axioms common_changes

end Switches

end
end RailBridge.SquareSwitch
