import FixedLift.Contract
import CutObjectives
import DirectedExpansion
import TourArcs

/-!
# Contraction with a bound on each support price

The maximum of the metric and the sum of the endpoint prices is a metric off the diagonal.
Its total reaches the lower bound from the vertex degrees. Each support edge attains equality.
-/

namespace RailBridge.Paired
open Finset FractionalCuts PairMeanCost CutObjectives TSPRealTours
open scoped Classical
noncomputable section

variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

/-- A contraction preserves the price bound on the support if it preserves the sum of prices. -/
theorem quotient_prices [Nontrivial Q] {k : ℕ} (hk : 0 < k) {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hxk : NatScaled k x)
    {pi : V → Q} (hpi : Function.Surjective pi) :
    ∃ y : Q → Q → ℝ, SubtourFeasible y ∧ NatScaled k y ∧
      ∀ d : Q → Q → ℝ, (∀ i j, d i j = d j i) → (∀ i, d i i = 0) →
        (∀ i j t, d i t ≤ d i j + d j t) → ∀ p : Q → ℝ,
        (∀ i, 0 ≤ p i) → (∑ i, p (pi i)) = ∑ i, p i →
        (∀ i j, 0 < x i j → d (pi i) (pi j) ≤ p (pi i) + p (pi j)) →
        ∀ i j, 0 < y i j → d i j ≤ p i + p j := by
  obtain ⟨y,hy,hky,hcost⟩ := exists_fixed_contracted_of_surjective hk hpi hx hxk
  refine ⟨y,hy,hky,?_⟩
  intro d ds dz dt p hp hsum hc
  let a (i j : Q) := if i = j then 0 else max (d i j) (p i + p j)
  have az (i : Q) : a i i = 0 := by simp [a]
  have asy (i j : Q) : a i j = a j i := by
    simp only [a,eq_comm (a := i),ds i j,add_comm (p i)]
  have ap (i j : Q) (h : i ≠ j) : p i + p j ≤ a i j := by
    rw [show a i j = _ from if_neg h]
    exact le_max_right _ _
  have ad (i j : Q) : d i j ≤ a i j := by
    by_cases h : i = j
    · subst j
      rw [dz,az]
    exact (le_max_left _ _).trans_eq (if_neg h).symm
  have at' (i j t : Q) : a i t ≤ a i j + a j t := by
    by_cases h : i = j
    · subst j
      rw [az,zero_add]
    by_cases h' : j = t
    · subst t
      rw [az,add_zero]
    have hb : p i + p t ≤ a i j + a j t := by
      linarith only [ap i j h,ap j t h',hp j]
    by_cases hq : i = t
    · subst t
      rw [az]
      exact (add_nonneg (hp i) (hp i)).trans hb
    rw [show a i t = _ from if_neg hq]
    exact max_le ((dt i j t).trans (add_le_add (ad i j) (ad j t))) hb
  have he : objective a y ≤ objective (fun i j => p i + p j) y := by
    refine (hcost a asy az at').trans ?_
    rw [objective_potential hy.symm hy.row_sum,← hsum,
      ← objective_potential hx.symm hx.row_sum (fun i => p (pi i))]
    unfold objective
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (by norm_num)
    rcases (hx.nonneg i j).eq_or_lt with hz|h
    · rw [← hz,mul_zero,mul_zero]
    apply mul_le_mul_of_nonneg_right _ h.le
    simp only [a]
    split
    · exact add_nonneg (hp _) (hp _)
    exact max_le (hc i j h) le_rfl
  have hle (i j : Q) : (p i + p j) * y i j ≤ a i j * y i j := by
    by_cases hij : i = j
    · subst j
      simp [hy.diag_zero]
    exact mul_le_mul_of_nonneg_right (ap i j hij) (hy.nonneg i j)
  intro i j hij
  refine le_of_not_gt fun hbad => not_lt_of_ge he ?_
  unfold objective
  refine mul_lt_mul_of_pos_left ?_ (by norm_num : (0 : ℝ) < 1 / 2)
  refine sum_lt_sum (fun u _ => sum_le_sum fun v _ => hle u v) ⟨i,mem_univ _,?_⟩
  refine sum_lt_sum (fun v _ => hle i v) ⟨j,mem_univ _,?_⟩
  exact mul_lt_mul_of_pos_right (hbad.trans_le (ad i j)) hij

#print axioms quotient_prices


omit [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] in
/-- A metric with zero-cost fibers factors through the selected representatives. -/
theorem fiber_metric_eq (c : V → V → ℝ)
    (hsymm : ∀ i j, c i j = c j i)
    (htriangle : ∀ i j k, c i k ≤ c i j + c j k)
    (pi : V → Q) (hpi : Function.Surjective pi)
    (hzero : ∀ i j, pi i = pi j → c i j = 0) (i j : V) :
    c i j = c (DirectedExpansion.fiberRep pi hpi (pi i))
      (DirectedExpansion.fiberRep pi hpi (pi j)) := by
  let ri := DirectedExpansion.fiberRep pi hpi (pi i)
  let rj := DirectedExpansion.fiberRep pi hpi (pi j)
  have hri : pi ri = pi i := DirectedExpansion.fiberRep_spec pi hpi (pi i)
  have hrj : pi rj = pi j := DirectedExpansion.fiberRep_spec pi hpi (pi j)
  have hir : c i ri = 0 := hzero i ri hri.symm
  have hrjz : c rj j = 0 := hzero rj j hrj
  have hri0 : c ri i = 0 := by rw [hsymm ri i,hir]
  have hjr : c j rj = 0 := by rw [hsymm j rj,hrjz]
  apply le_antisymm
  · calc
      c i j ≤ c i ri + c ri j := htriangle i ri j
      _ ≤ c i ri + (c ri rj + c rj j) := add_le_add_left (htriangle ri rj j) _
      _ = c ri rj := by rw [hir,hrjz]; ring
  · calc
      c ri rj ≤ c ri i + c i rj := htriangle ri i rj
      _ ≤ c ri i + (c i j + c j rj) := add_le_add_left (htriangle i j rj) _
      _ = c i j := by rw [hri0,hjr]; ring

omit [Fintype Q] in
/-- Expand a quotient tour and move its anchor to the selected initial vertex. -/
theorem fiber_tour (pi : V → Q) (hpi : Function.Surjective pi)
    (r : V) {a : Q} {l : List Q} (ht : IsTour a l) :
    ∃ m : List V, IsTour r m ∧ ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∀ i j, pi i = pi j → c i j = 0) →
      pathCost c r m r = pathCost
        (fun u v ↦ c (DirectedExpansion.fiberRep pi hpi u)
          (DirectedExpansion.fiberRep pi hpi v)) a l a := by
  have hclone := DirectedExpansion.cloneTour_isTour pi hpi ht
  obtain ⟨m,hm,hcost⟩ := SelectedCutTours.reanchor r
    (DirectedExpansion.cloneRoot pi hpi a) hclone
  refine ⟨m,hm,?_⟩
  intro c hsymm hdiag htriangle hzero
  let d : Q → Q → ℝ := fun u v ↦ c (DirectedExpansion.fiberRep pi hpi u)
    (DirectedExpansion.fiberRep pi hpi v)
  have hd : ∀ q, d q q = 0 := by
    intro q
    exact hdiag _
  rw [hcost c]
  have hproject := DirectedExpansion.projected_cost pi hpi d hd a l
  rw [← hproject]
  congr 1
  funext i j
  exact fiber_metric_eq c hsymm htriangle pi hpi hzero i j

omit [DecidableEq V] in
/-- A sum over the domain counts each positive fiber value once. -/
theorem sum_comp_eq_sum_of_singleton_positive
    (pi : V → Q) (hpi : Function.Surjective pi) (p : Q → ℝ)
    (hsingle : ∀ u v, pi u = pi v → u ≠ v → p (pi u) = 0) :
    (∑ v, p (pi v)) = ∑ q, p q := by
  rw [← Fintype.sum_fiberwise pi (fun v ↦ p (pi v))]
  apply Fintype.sum_congr
  intro q
  let rq : {v : V // pi v = q} :=
    ⟨DirectedExpansion.fiberRep pi hpi q,
      DirectedExpansion.fiberRep_spec pi hpi q⟩
  rw [Fintype.sum_eq_single rq]
  · exact congrArg p rq.property
  intro v hv
  apply hsingle v.val rq.val
  · exact v.property.trans rq.property.symm
  exact fun heq ↦ hv (Subtype.ext heq)

#print axioms fiber_metric_eq
#print axioms fiber_tour
#print axioms sum_comp_eq_sum_of_singleton_positive

end
end RailBridge.Paired
