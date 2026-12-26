import CapPairCover
import RailMatchingWalk
import CycleExpansion

/-!
# Fixed tours for triangles and two short cycles

Use the same multiplier for all nonnegative path lengths on a fixed
port permutation. All the walks can have exact total edge counts.
-/

namespace RailBridge.CapWord
open Finset Subdivision Subdivision.LineCore RailMixture FractionalCuts TSPRealTours
noncomputable section

variable {E I J V : Type} [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    [Fintype V] [DecidableEq V] {R : Equiv.Perm (E × Bool)}
    {U : Word I (E × Bool)} {W : Word J (E × Bool)}

/-- Each retained row gives four walks for all nonnegative path lengths.
The connectors need no additional copies of the rows. -/
theorem Pair.tours (h : Pair R U W)
    (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card)
    {k : ℕ} (hk : 0 < k) (S : Fin (3*k) → Finset (E × Bool))
    (hp : ∀ a, CapComplement R (S a)) (hu : ∀ p, (∑ a, useArc (S a) p) = 2*k) :
    let n := 4*k
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      3 ≤ Fintype.card V → ∀ (r : V) (L : E → List V) (x : V → V → ℝ),
      (∀ v, ∃ e, v ∈ L e) → (∀ e, 1 ≤ (L e).length) →
      SubtourFeasible x →
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L R c / 2) →
      EqualTours r x n ∧ ∃ F : Fin (3*n) → V → V → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * n * x u v := by
  intro n
  have hn : 0 < n := by unfold n; positivity
  have hc := h.split_cover hs ht hR h4 S hp hu
  intro V _ _ hV r L x hl hd hx hv
  have hw := walk_budget_of_split hl hd hR hx hv hc
  exact ⟨hw.equalTours hV r hn,CyclePorts.exact_of_budget r L R hx hv hn hw⟩

/-- The paths, the cycles and the four-crossing test suffice for a feasible
point and an exact list of walks. A single list of tours serves all metrics. -/
theorem Pair.expansion (h : Pair R U W)
    (hs : Fintype.card I ≤ 5) (ht : Fintype.card J ≤ 5)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ f : E → Bool, PathSubtour.Nonconstant f →
      4 ≤ (univ.filter fun p : E × Bool => f p.1 ≠ f (R p).1).card)
    (h2 : ∀ p, R (R p) ≠ p)
    (r : V) (L : E → List V) (hall : ∀ e, (L e).Nodup)
    (hd : ∀ e f, e ≠ f → (L e).Disjoint (L f))
    (hl : ∀ v, ∃ e, v ∈ L e) (hn : ∀ e, 2 ≤ (L e).length)
    (hv : 3 ≤ Fintype.card V) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ e, line c (L e)) + portSum r L R c / 2) ∧
      ∃ n : ℕ, 0 < n ∧ EqualTours r x n ∧ ∃ F : Fin (3*n) → V → V → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * n * x u v := by
  letI : Nonempty E := ⟨(hl r).choose⟩
  obtain ⟨x,hx,hval⟩ := exists_factor_point r L hall hd hl hn R hR h4
  obtain ⟨k,hk,S,hp,hu⟩ := retained_rows hR h4 h2
  exact ⟨x,hx,hval,4*k,by positivity,h.tours hs ht hR h4 hk S hp hu hv r L x hl (fun e => Nat.le_of_succ_le (hn e)) hx hval⟩

#print axioms Pair.tours
#print axioms Pair.expansion

end
end RailBridge.CapWord
