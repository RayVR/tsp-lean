import CycleMidpoint.Progress

/-!
# Uniform decomposition on a prescribed region
-/

namespace CycleMidpoint

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {a b x : V → V → ℝ}

/-- Each proper tight shore in the region has an internal unit edge.
A singleton has no internal edge and does not enter the test. -/
def UnitShores (x : V → V → ℝ) (D : Finset V) : Prop :=
  ∀ S ⊆ D, 2 ≤ S.card → Sᶜ.Nonempty → cutWeight x S = 2 →
    ∃ i ∈ S, ∃ j ∈ S, x i j = 1

/-- Each changed edge has its two ends in the region. -/
def FixedOutside (x a : V → V → ℝ) (D : Finset V) : Prop :=
  ∀ i j, i ∉ D ∨ j ∉ D → a i j = x i j

private theorem split (D : Finset V) (hx : SubtourFeasible x) (hx' : Half x)
    (hn : ¬UnitShores x D) :
    ∃ a b : V → V → ℝ,
      SubtourFeasible a ∧ Half a ∧ FixedOutside x a D ∧
      SubtourFeasible b ∧ Half b ∧ FixedOutside x b D ∧
      (∀ i j, a i j + b i j = 2 * x i j) ∧
      (halves a).card + 8 ≤ (halves x).card ∧
      (halves b).card + 8 ≤ (halves x).card := by
  unfold UnitShores at hn
  push_neg at hn
  obtain ⟨S, hSD, hs, hc, ht, hu⟩ := hn
  obtain ⟨a, b, ha, hb, ha', hb', hm, hout, hne⟩ :=
    midpoint_of_tight_shore_without_units hx hx' hs hc ht hu
  have hf (i j) (h : i ∉ D ∨ j ∉ D) :=
    hout i j (h.imp (fun h hi => h (hSD hi)) (fun h hj => h (hSD hj)))
  exact ⟨a, b, ha, ha', fun i j h => (hf i j h).1, hb, hb', fun i j h => (hf i j h).2,
    hm, halves_drop ha hb ha' hb' hx' hm hne,
    halves_drop hb ha hb' ha' hx' (fun i j => (add_comm _ _).trans (hm i j)) hne.symm⟩

/-- Each binary choice removes four or more undirected half edges.
Repeat terminal tables to fill the list. -/
theorem dyadic {x : V → V → ℝ} (D : Finset V) (hx : SubtourFeasible x) (hx' : Half x)
    (m : ℕ) (hbudget : (halves x).card / 8 ≤ m) :
    ∃ y : Fin (2 ^ m) → V → V → ℝ,
      (∀ t, SubtourFeasible (y t) ∧ Half (y t) ∧ FixedOutside x (y t) D ∧ UnitShores (y t) D) ∧
      ∀ i j, (∑ t, y t i j) = (2 : ℝ) ^ m * x i j := by
  classical
  by_cases hfinal : UnitShores x D
  · exact ⟨fun _ => x, fun _ => ⟨hx, hx', fun _ _ _ => rfl, hfinal⟩,
      fun _ _ => by simp [nsmul_eq_mul]⟩
  obtain ⟨a, b, ha, ha', hfa, hb, hb', hfb, hm, ca, cb⟩ := split D hx hx' hfinal
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨u, hu, hmu⟩ := dyadic D ha ha' m (by omega)
    obtain ⟨v, hv, hmv⟩ := dyadic D hb hb' m (by omega)
    rw [pow_succ (2 : ℕ), mul_two]
    refine ⟨Fin.append u v, ?_, ?_⟩
    · intro t
      refine Fin.addCases ?_ ?_ t
      · intro i
        rw [Fin.append_left]
        obtain ⟨h, hh, hf, hs⟩ := hu i
        exact ⟨h, hh, fun i j h => (hf i j h).trans (hfa i j h), hs⟩
      · intro i
        rw [Fin.append_right]
        obtain ⟨h, hh, hf, hs⟩ := hv i
        exact ⟨h, hh, fun i j h => (hf i j h).trans (hfb i j h), hs⟩
    · intro i j
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hmu, hmv]
      rw [← mul_add, hm, pow_succ, mul_assoc]
termination_by m

/-- Each feasible half-integral point is the uniform mean of at most
two to the power of half the number of cities such points. -/
theorem uniform_unit_shores (D : Finset V) (hx : SubtourFeasible x) (hx' : Half x) :
    ∃ y : Fin (2 ^ (Fintype.card V / 2)) → V → V → ℝ,
      (∀ t, SubtourFeasible (y t) ∧ Half (y t) ∧ FixedOutside x (y t) D ∧ UnitShores (y t) D) ∧
      ∀ i j, (∑ t, y t i j) = (2 : ℝ) ^ (Fintype.card V / 2) * x i j :=
  dyadic D hx hx' _ (by have := halves_card_le hx; omega)

/-- A simple quartic point has a split away from a specified vertex,
even if the graph has nontrivial four-edge cuts. -/
theorem split_away (hn : 3 ≤ Fintype.card V) (hx : SubtourFeasible x)
    (hh : ∀ i j, x i j = 0 ∨ x i j = 1 / 2) (r : V) :
    ∃ a b : V → V → ℝ,
      SubtourFeasible a ∧ Half a ∧ (∀ j, a r j = x r j) ∧
      SubtourFeasible b ∧ Half b ∧ (∀ j, b r j = x r j) ∧
      (∀ i j, a i j + b i j = 2 * x i j) ∧
      (halves a).card + 8 ≤ (halves x).card ∧
      (halves b).card + 8 ≤ (halves x).card := by
  have hx' : Half x := fun i j => (hh i j).imp_right Or.inl
  have hno : ¬UnitShores x ({r}ᶜ) := by
    intro hu
    obtain ⟨i, _, j, _, hj⟩ := hu {r}ᶜ (Subset.refl _) (by
      rw [card_compl, card_singleton]
      omega) (by simp) ((cutWeight_compl hx.symm _).trans (hx.degree_two r))
    rcases hh i j with h | h <;> linarith
  obtain ⟨a, b, ha, ha', hfa, hb, hb', hfb, hm, ca, cb⟩ := split _ hx hx' hno
  exact ⟨a, b, ha, ha', fun j => hfa _ j (.inl (by simp)),
    hb, hb', fun j => hfb _ j (.inl (by simp)), hm, ca, cb⟩

omit [DecidableEq V] in
private theorem mean_objective {m : ℕ} (y : Fin (2 ^ m) → V → V → ℝ)
    (hm : ∀ i j, (∑ t, y t i j) = (2 : ℝ) ^ m * x i j) (c : V → V → ℝ) :
    (∑ t, objective c (y t)) = ∑ _t : Fin (2 ^ m), objective c x := by
  calc
    _ = ∑ t, objective (y t) c := sum_congr rfl fun _ _ => CutObjectives.objective_comm _ _
    _ = _ := by
      rw [← CutObjectives.objective_sum]
      simp only [hm, CutObjectives.objective_mul, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [CutObjectives.objective_comm]

/-- One member costs no more and retains each linear objective at its minimum
if the initial point minimizes that objective. -/
theorem unit_shores_no_dearer (hx : SubtourFeasible x) (hx' : Half x)
    (c : V → V → ℝ) :
    ∃ z, SubtourFeasible z ∧ Half z ∧ UnitShores z univ ∧ objective c z ≤ objective c x ∧
      ∀ d, IsLPOptimum d x → IsLPOptimum d z := by
  obtain ⟨y, hy, hm⟩ := uniform_unit_shores univ hx hx'
  have ht : ∃ t, objective c (y t) ≤ objective c x := by
    by_contra! h
    have hn : (univ : Finset (Fin (2 ^ (Fintype.card V / 2)))).Nonempty :=
      card_pos.mp (by simp)
    have hs := sum_lt_sum_of_nonempty hn (fun i _ => h i)
    exact hs.ne (mean_objective y hm c).symm
  obtain ⟨t, ht⟩ := ht
  obtain ⟨hz, hz', _, hu⟩ := hy t
  refine ⟨y t, hz, hz', hu, ht, ?_⟩
  intro d hd
  have hle : objective d (y t) ≤ objective d x := by
    by_contra! h
    have hs := sum_lt_sum (s := univ) (fun i _ => hd.2 (y i) (hy i).1)
      ⟨t, mem_univ _, h⟩
    exact hs.ne (mean_objective y hm d).symm
  exact ⟨hz, fun w hw => hle.trans (hd.2 w hw)⟩

/-- The same cities and prices give a violation with a unit edge in each
nonsingleton tight shore. -/
theorem unit_shore_violation (hx : SubtourFeasible x) (hx' : Half x)
    (r : V) (c : V → V → ℝ)
    (hgap : ∀ l, TSPRealTours.IsTour r l →
      4 / 3 * objective c x < TSPRealTours.pathCost c r l r) :
    ∃ z, SubtourFeasible z ∧ Half z ∧ UnitShores z univ ∧
      (∀ d, IsLPOptimum d x → IsLPOptimum d z) ∧
      ∀ l, TSPRealTours.IsTour r l →
        4 / 3 * objective c z < TSPRealTours.pathCost c r l r := by
  obtain ⟨z, hz, hz', hu, hle, hopt⟩ := unit_shores_no_dearer hx hx' c
  refine ⟨z, hz, hz', hu, hopt, ?_⟩
  intro l hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by norm_num)) (hgap l hl)

#print axioms uniform_unit_shores
#print axioms split_away
#print axioms unit_shore_violation

end

end CycleMidpoint
