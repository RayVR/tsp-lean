import PortStars.Substitution
import CycleMixtures.Profile

/-!
# The same strict bound at each depth

For a common capacity b at most one sixth, a block with m internal
edges preserves b if m times (1 − 6b) is at most one.
-/

namespace RailBridge.CycleMixture
open Finset Paired Uniform PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

private theorem local_rate {b : ℝ} (hb : b ≤ 1/6) {m : ℕ}
    (hm : (1 - 6*b) * m ≤ 1) {k : ℕ} (hk : k ≤ m) :
    ((k - 1 : ℕ) : ℝ) ≤ 6 * (k * b) := by
  by_cases hz : k = 0
  · simp [hz]
  have h : (1 - 6*b) * k ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (k : ℝ) ≤ m) (by linarith)).trans hm
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  linarith only [h]

theorem link_quartic (hd : ∀ v, (star g v).card = 4)
    (h : ∀ i, PortCondition g (block l i)) (hq : Quartic (linkGraph g l)) :
    Quartic g := by
  apply port_quartic hd h
  intro A hn hp
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hp)
  rw [← link_cut,card_border_boundary]
  exact hq.cuts _ ⟨i,j,by simp [hi,hj]⟩

/-- Use the output again as a quotient. No coloring or girth condition
on the expanded graph enters this step. -/
theorem uniform_expansion [Nonempty V] {b : ℝ} (hd : ∀ v, (star g v).card = 4)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h : ∀ i, PortCondition g (block l i))
    (hb : b ≤ 1/6)
    (hm : ∀ i, (1 - 6*b) * (inside g (block l i)).card ≤ 1) :
    Quartic (linkGraph g l) ∧ PairBudget (linkGraph g l) (fun _ => b) →
    Quartic g ∧ PairBudget g (fun _ => b) := by
  rintro ⟨hq,hp⟩
  have hg := link_quartic hd h hq
  refine ⟨hg,PairBudget.expand (b := fun _ => b) hp hg (port_onto h)
    (fun i => (h i).responds hg hl) (fun i P hs => ?_)⟩
  rw [sum_const,nsmul_eq_mul]
  exact local_rate hb (hm i) (card_le_card hs)

open FractionalCuts TSPRealTours

theorem budget_tours [Nontrivial V] {b : ℝ} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h : Quartic g ∧ PairBudget g (fun _ => b)) (r : V) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤ (1 + 2*b) * objective c (graphPoint 4 g) :=
  ⟨h.1.feasible hl,h.2.uniform_tours r (quartic_joins h.1) (CycleMidpoint.quartic_even h.1)⟩

#print axioms uniform_expansion
#print axioms budget_tours

end
end RailBridge.CycleMixture
