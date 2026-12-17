import PotentialPaths
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GaugePaths

section Graph

variable {V : Type*}

/-- Directed adjacency on `V × Bool` with arcs between different vertices of opposite labels. -/
def gaugeAdj (u v : V × Bool) : Prop :=
  u.1 ≠ v.1 ∧ u.2 ≠ v.2

instance instDecidableGaugeAdj [DecidableEq V] : DecidableRel (gaugeAdj (V := V)) := by
  intro u v
  unfold gaugeAdj
  infer_instance

/-- Arc weight of the difference-constraint graph for `c` and `ε`. -/
def gaugeWeight {α : Type*} [AddGroup α] (c : V → V → α) (ε : α) (u v : V × Bool) : α :=
  match u.2, v.2 with
  | false, true => c u.1 v.1 + ε
  | true, false => -c v.1 u.1 + ε
  | _, _ => 0

/-- Make a graph potential on `V × Bool` from a vertex potential `p`. -/
def liftPotential {α : Type*} [Neg α] (p : V → α) : V × Bool → α
  | (i, true) => p i
  | (i, false) => -p i

/-- Calculate a vertex potential from a graph potential `d` on `V × Bool`. -/
def extractPotential {α : Type*} [Sub α] [Div α] [OfNat α 2] (d : V × Bool → α) (i : V) : α :=
  (d (i, true) - d (i, false)) / 2

theorem gaugeAdj_false_true {i j : V} (hij : i ≠ j) :
    gaugeAdj (i, false) (j, true) :=
  ⟨hij, Bool.false_ne_true⟩

theorem gaugeAdj_true_false {i j : V} (hij : i ≠ j) :
    gaugeAdj (j, true) (i, false) :=
  ⟨hij.symm, Bool.false_ne_true.symm⟩

theorem gaugeWeight_false_true {α : Type*} [AddGroup α] (c : V → V → α) (ε : α) (i j : V) :
    gaugeWeight c ε (i, false) (j, true) = c i j + ε :=
  rfl

theorem gaugeWeight_true_false {α : Type*} [AddGroup α] (c : V → V → α) (ε : α) (i j : V) :
    gaugeWeight c ε (j, true) (i, false) = -c i j + ε :=
  rfl

theorem card_prod_bool [Fintype V] :
    Fintype.card (V × Bool) = 2 * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- A vertex potential with off-diagonal error at most `ε` gives a feasible graph potential. -/
theorem isPotential_liftPotential {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {c : V → V → α} {ε : α} {p : V → α}
    (hp : ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε) :
    PotentialPaths.IsPotential (gaugeAdj (V := V)) (gaugeWeight c ε) (liftPotential p) := by
  intro u v huv
  rcases u with ⟨a, ba⟩
  rcases v with ⟨b, bb⟩
  rcases huv with ⟨hab, hba⟩
  cases ba <;> cases bb
  · exact False.elim (hba rfl)
  · have hbound := abs_le.mp (hp a b hab)
    have hlow : -ε ≤ c a b - p a - p b := hbound.1
    simp only [liftPotential, gaugeWeight]
    have h1 : p b - (c a b - p a) ≤ ε := by
      have := neg_le_neg hlow
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have h2 : p b + (-(c a b) + p a) ≤ ε := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
    have h3 : p b + (-(c a b) + p a) + (c a b + -p a) ≤ ε + (c a b + -p a) :=
      add_le_add_right h2 _
    have hlhs : p b + (-(c a b) + p a) + (c a b + -p a) = p b := by
      abel
    have hrhs : ε + (c a b + -p a) = -p a + (c a b + ε) := by
      abel
    rw [hlhs, hrhs] at h3
    exact h3
  · have hba' : b ≠ a := hab.symm
    have hbound := abs_le.mp (hp b a hba')
    have hhigh : c b a - p b - p a ≤ ε := hbound.2
    simp only [liftPotential, gaugeWeight]
    have h1 : (c b a - p b - p a) + (-c b a + p a) ≤ ε + (-c b a + p a) :=
      add_le_add_right hhigh _
    have hlhs : (c b a - p b - p a) + (-c b a + p a) = -p b := by
      abel
    have hrhs : ε + (-c b a + p a) = p a + (-c b a + ε) := by
      abel
    rw [hlhs, hrhs] at h1
    exact h1
  · exact False.elim (hba rfl)

/-- A feasible graph potential for symmetric off-diagonal data gives a vertex potential with error at most `ε`. -/
theorem gaugeBound_extractPotential {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {c : V → V → α} {ε : α} {d : V × Bool → α}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hd : PotentialPaths.IsPotential (gaugeAdj (V := V)) (gaugeWeight c ε) d) :
    ∀ i j : V, i ≠ j → |c i j - extractPotential d i - extractPotential d j| ≤ ε := by
  intro i j hij
  have h1 : d (j, true) ≤ d (i, false) + (c i j + ε) :=
    hd (i, false) (j, true) (gaugeAdj_false_true hij)
  have h2 : d (i, true) ≤ d (j, false) + (c j i + ε) :=
    hd (j, false) (i, true) (gaugeAdj_false_true hij.symm)
  have h3 : d (i, false) ≤ d (j, true) + (-c i j + ε) :=
    hd (j, true) (i, false) (gaugeAdj_true_false hij)
  have h4 : d (j, false) ≤ d (i, true) + (-c j i + ε) :=
    hd (i, true) (j, false) (gaugeAdj_true_false hij.symm)
  have hsym : c j i = c i j := (hc i j hij).symm
  rw [hsym] at h2 h4
  rw [abs_le]
  unfold extractPotential
  constructor <;> linarith

end Graph

section RationalSolver

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Calculate a vertex potential for `c` and `ε`, or return `none` if no potential exists. -/
def solve (c : V → V → ℚ) (ε : ℚ) : Option (V → ℚ) :=
  let d := PotentialPaths.bfPotential (gaugeAdj (V := V)) (gaugeWeight c ε)
  if PotentialPaths.isPotentialCheck (gaugeAdj (V := V)) (gaugeWeight c ε) d then
    some (extractPotential d)
  else
    none

/-- When `solve` returns `some p`, `p` obeys the off-diagonal bound for symmetric data. -/
theorem solve_sound {c : V → V → ℚ} {ε : ℚ} {p : V → ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hsolve : solve c ε = some p) :
    ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε := by
  unfold solve at hsolve
  dsimp only at hsolve
  split at hsolve
  · rename_i hcheck
    have hpot :
        PotentialPaths.IsPotential (gaugeAdj (V := V)) (gaugeWeight c ε)
          (PotentialPaths.bfPotential (gaugeAdj (V := V)) (gaugeWeight c ε)) :=
      (PotentialPaths.isPotentialCheck_eq_true_iff _ _ _).mp hcheck
    injection hsolve with hp
    subst hp
    exact gaugeBound_extractPotential hc hpot
  · cases hsolve

/-- When `solve` returns `none`, a negative closed walk of length at most `2 * Fintype.card V` exists. -/
theorem solve_none_implies_negative_walk {c : V → V → ℚ} {ε : ℚ}
    (hnone : solve c ε = none) :
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (gaugeAdj (V := V)) v v),
      1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ w.weight (gaugeWeight c ε) < 0 := by
  unfold solve at hnone
  dsimp only at hnone
  split at hnone
  · cases hnone
  · rename_i hcheck
    have hnotpot :
        ¬ PotentialPaths.IsPotential (gaugeAdj (V := V)) (gaugeWeight c ε)
            (PotentialPaths.bfPotential (gaugeAdj (V := V)) (gaugeWeight c ε)) := by
      intro hpot
      exact hcheck ((PotentialPaths.isPotentialCheck_eq_true_iff _ _ _).mpr hpot)
    rcases PotentialPaths.bfPotential_dichotomy_rat (gaugeAdj (V := V)) (gaugeWeight c ε) with
      hpot | ⟨v, w, hpos, hlen, hneg⟩
    · exact False.elim (hnotpot hpot)
    · rw [card_prod_bool] at hlen
      exact ⟨v, w, hpos, hlen, hneg⟩

/-- If a negative closed walk exists, `solve` returns `none`. -/
theorem solve_eq_none_of_negative_walk {c : V → V → ℚ} {ε : ℚ}
    {v : V × Bool} (w : PotentialPaths.Walk (gaugeAdj (V := V)) v v)
    (hneg : w.weight (gaugeWeight c ε) < 0) :
    solve c ε = none := by
  unfold solve
  dsimp only
  split
  · rename_i hcheck
    have hpot :
        PotentialPaths.IsPotential (gaugeAdj (V := V)) (gaugeWeight c ε)
          (PotentialPaths.bfPotential (gaugeAdj (V := V)) (gaugeWeight c ε)) :=
      (PotentialPaths.isPotentialCheck_eq_true_iff _ _ _).mp hcheck
    have hnonneg : 0 ≤ w.weight (gaugeWeight c ε) :=
      PotentialPaths.closed_walk_weight_nonneg_of_feasible ⟨_, hpot⟩ w
    exact False.elim (not_lt_of_ge hnonneg hneg)
  · rfl

/-- The solver returns `some p` if and only if a rational vertex potential exists. -/
theorem solve_some_iff_exists_rat {c : V → V → ℚ} {ε : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) :
    (∃ p : V → ℚ, solve c ε = some p) ↔
      (∃ p : V → ℚ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε) := by
  constructor
  · rintro ⟨p, hsolve⟩
    exact ⟨p, solve_sound hc hsolve⟩
  · rintro ⟨p, hp⟩
    cases h : solve c ε with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      rcases solve_none_implies_negative_walk h with ⟨v, w, _, _, hneg⟩
      have hfeas : PotentialPaths.Feasible (gaugeAdj (V := V)) (gaugeWeight c ε) :=
        ⟨liftPotential p, isPotential_liftPotential hp⟩
      have hnonneg : 0 ≤ w.weight (gaugeWeight c ε) :=
        PotentialPaths.closed_walk_weight_nonneg_of_feasible hfeas w
      exact not_lt_of_ge hnonneg hneg

theorem solve_isSome_iff_exists_rat {c : V → V → ℚ} {ε : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) :
    (solve c ε).isSome ↔
      (∃ p : V → ℚ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε) :=
  Option.isSome_iff_exists.trans (solve_some_iff_exists_rat hc)

end RationalSolver

section RealEquivalence

variable {V : Type*}

/-- The walk weight of real casts equals the real cast of the rational walk weight. -/
theorem walk_weight_cast_real {U : Type*} {adj : U → U → Prop} (w : U → U → ℚ)
    {u v : U} (p : PotentialPaths.Walk adj u v) :
    p.weight (fun a b => (w a b : ℝ)) = ((p.weight w : ℚ) : ℝ) := by
  induction p with
  | nil _ => simp [PotentialPaths.Walk.weight]
  | cons _ q ih => simp [PotentialPaths.Walk.weight, ih]

/-- Real casts of rational inputs give the real cast of `gaugeWeight`. -/
theorem gaugeWeight_cast_real (c : V → V → ℚ) (ε : ℚ) (u v : V × Bool) :
    gaugeWeight (fun i j => (c i j : ℝ)) (ε : ℝ) u v = ((gaugeWeight c ε u v : ℚ) : ℝ) := by
  cases hu : u.2 <;> cases hv : v.2 <;> simp [gaugeWeight, hu, hv]

variable [Fintype V] [DecidableEq V]

/-- The rational solver returns `some p` if and only if a real vertex potential exists. -/
theorem solve_some_iff_exists_real {c : V → V → ℚ} {ε : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) :
    (∃ p : V → ℚ, solve c ε = some p) ↔
      (∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ (ε : ℝ)) := by
  constructor
  · rintro ⟨p, hsolve⟩
    have hp := solve_sound hc hsolve
    refine ⟨fun i => (p i : ℝ), ?_⟩
    intro i j hij
    have hq := hp i j hij
    dsimp only
    exact_mod_cast hq
  · rintro ⟨p, hp⟩
    cases h : solve c ε with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      rcases solve_none_implies_negative_walk h with ⟨v, w, _, _, hneg⟩
      have hfeas :
          PotentialPaths.Feasible (gaugeAdj (V := V))
            (gaugeWeight (fun i j => (c i j : ℝ)) (ε : ℝ)) :=
        ⟨liftPotential p, isPotential_liftPotential hp⟩
      have hnonneg :
          0 ≤ w.weight (gaugeWeight (fun i j => (c i j : ℝ)) (ε : ℝ)) :=
        PotentialPaths.closed_walk_weight_nonneg_of_feasible hfeas w
      have hcast :
          w.weight (gaugeWeight (fun i j => (c i j : ℝ)) (ε : ℝ)) =
            ((w.weight (gaugeWeight c ε) : ℚ) : ℝ) := by
        have hfun :
            gaugeWeight (fun i j => (c i j : ℝ)) (ε : ℝ) =
              fun a b => ((gaugeWeight c ε a b : ℚ) : ℝ) := by
          funext a b
          exact gaugeWeight_cast_real c ε a b
        rw [hfun]
        exact walk_weight_cast_real (gaugeWeight c ε) w
      rw [hcast] at hnonneg
      have hqnonneg : 0 ≤ w.weight (gaugeWeight c ε) := Rat.cast_nonneg.mp hnonneg
      exact not_lt_of_ge hqnonneg hneg

/-- For rational inputs, a rational vertex potential exists if and only if a real vertex potential exists. -/
theorem exists_rat_iff_exists_real {c : V → V → ℚ} {ε : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i) :
    (∃ p : V → ℚ, ∀ i j : V, i ≠ j → |c i j - p i - p j| ≤ ε) ↔
      (∃ p : V → ℝ, ∀ i j : V, i ≠ j → |(c i j : ℝ) - p i - p j| ≤ (ε : ℝ)) :=
  (solve_some_iff_exists_rat hc).symm.trans (solve_some_iff_exists_real hc)

end RealEquivalence

section RelativeReference

variable {V : Type*}

/-- The difference of two symmetric off-diagonal functions has symmetric off-diagonal values. -/
theorem sub_offDiag_symm {α : Type*} [Sub α] {c U : V → V → α}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i) :
    ∀ i j : V, i ≠ j → (c - U) i j = (c - U) j i := by
  intro i j hij
  change c i j - U i j = c j i - U j i
  rw [hc i j hij, hU i j hij]

variable [Fintype V] [DecidableEq V]

/-- Calculate a vertex potential for `c - U` with tolerance `ε`. -/
def solveRelative (c U : V → V → ℚ) (ε : ℚ) : Option (V → ℚ) :=
  solve (c - U) ε

/-- When `solveRelative` returns `some p`, `U` plus `p` stays within `ε` of `c` on off-diagonal pairs. -/
theorem solveRelative_sound {c U : V → V → ℚ} {ε : ℚ} {p : V → ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i)
    (hsolve : solveRelative c U ε = some p) :
    ∀ i j : V, i ≠ j → |c i j - (U i j + p i + p j)| ≤ ε := by
  have hbound := solve_sound (sub_offDiag_symm hc hU) hsolve
  intro i j hij
  have h := hbound i j hij
  have heq : c i j - (U i j + p i + p j) = (c - U) i j - p i - p j := by
    change c i j - (U i j + p i + p j) = c i j - U i j - p i - p j
    ring
  rw [heq]
  exact h

/-- When `solveRelative` returns `none`, a negative closed walk exists for `c - U`. -/
theorem solveRelative_none_implies_negative_walk {c U : V → V → ℚ} {ε : ℚ}
    (hnone : solveRelative c U ε = none) :
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (gaugeAdj (V := V)) v v),
      1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ w.weight (gaugeWeight (c - U) ε) < 0 :=
  solve_none_implies_negative_walk hnone

/-- The relative solver returns `some p` if and only if a rational relative potential exists. -/
theorem solveRelative_some_iff_exists_rat {c U : V → V → ℚ} {ε : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i) :
    (∃ p : V → ℚ, solveRelative c U ε = some p) ↔
      (∃ p : V → ℚ, ∀ i j : V, i ≠ j → |c i j - (U i j + p i + p j)| ≤ ε) := by
  have hiff := solve_some_iff_exists_rat (ε := ε) (sub_offDiag_symm hc hU)
  refine hiff.trans ?_
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, fun i j hij => ?_⟩
  · have h := hp i j hij
    have heq : c i j - (U i j + p i + p j) = (c - U) i j - p i - p j := by
      change c i j - (U i j + p i + p j) = c i j - U i j - p i - p j
      ring
    rwa [heq]
  · have h := hp i j hij
    have heq : (c - U) i j - p i - p j = c i j - (U i j + p i + p j) := by
      change c i j - U i j - p i - p j = c i j - (U i j + p i + p j)
      ring
    rwa [heq]

/-- The relative solver returns `some p` if and only if a real relative potential exists. -/
theorem solveRelative_some_iff_exists_real {c U : V → V → ℚ} {ε : ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i) :
    (∃ p : V → ℚ, solveRelative c U ε = some p) ↔
      (∃ p : V → ℝ, ∀ i j : V, i ≠ j →
        |(c i j : ℝ) - ((U i j : ℝ) + p i + p j)| ≤ (ε : ℝ)) := by
  have hiff := solve_some_iff_exists_real (ε := ε) (sub_offDiag_symm hc hU)
  refine hiff.trans ?_
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, fun i j hij => ?_⟩
  · have h := hp i j hij
    have heq :
        (c i j : ℝ) - ((U i j : ℝ) + p i + p j) = ((c - U) i j : ℝ) - p i - p j := by
      change (c i j : ℝ) - ((U i j : ℝ) + p i + p j) = ((c i j - U i j : ℚ) : ℝ) - p i - p j
      push_cast
      ring
    rwa [heq]
  · have h := hp i j hij
    have heq :
        ((c - U) i j : ℝ) - p i - p j = (c i j : ℝ) - ((U i j : ℝ) + p i + p j) := by
      change ((c i j - U i j : ℚ) : ℝ) - p i - p j = (c i j : ℝ) - ((U i j : ℝ) + p i + p j)
      push_cast
      ring
    rwa [heq]

end RelativeReference

section Examples

/-- Symmetric pairwise data on `Fin 3` from the vertex potentials `1`, `2`, and `4`. -/
def ex3Data (i j : Fin 3) : ℚ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 3
  | 0, 2 | 2, 0 => 5
  | 1, 2 | 2, 1 => 6
  | _, _ => 0

theorem ex3Data_symm : ∀ i j : Fin 3, i ≠ j → ex3Data i j = ex3Data j i := by
  intro i j _
  fin_cases i <;> fin_cases j <;> rfl

private theorem inNeighbors_fin3_0f :
    PotentialPaths.inNeighbors (gaugeAdj (V := Fin 3)) (0, false) = {(1, true), (2, true)} := by
  decide

private theorem inNeighbors_fin3_1f :
    PotentialPaths.inNeighbors (gaugeAdj (V := Fin 3)) (1, false) = {(0, true), (2, true)} := by
  decide

private theorem inNeighbors_fin3_2f :
    PotentialPaths.inNeighbors (gaugeAdj (V := Fin 3)) (2, false) = {(0, true), (1, true)} := by
  decide

private theorem inNeighbors_fin3_0t :
    PotentialPaths.inNeighbors (gaugeAdj (V := Fin 3)) (0, true) = {(1, false), (2, false)} := by
  decide

private theorem inNeighbors_fin3_1t :
    PotentialPaths.inNeighbors (gaugeAdj (V := Fin 3)) (1, true) = {(0, false), (2, false)} := by
  decide

private theorem inNeighbors_fin3_2t :
    PotentialPaths.inNeighbors (gaugeAdj (V := Fin 3)) (2, true) = {(0, false), (1, false)} := by
  decide

private theorem bfStep_fin3_0f (w : Fin 3 × Bool → Fin 3 × Bool → ℚ) (d : Fin 3 × Bool → ℚ) :
    PotentialPaths.bfStep (gaugeAdj (V := Fin 3)) w d (0, false) =
      min (d (1, true) + w (1, true) (0, false))
        (min (d (2, true) + w (2, true) (0, false)) (d (0, false))) := by
  simp [PotentialPaths.bfStep, inNeighbors_fin3_0f]

private theorem bfStep_fin3_1f (w : Fin 3 × Bool → Fin 3 × Bool → ℚ) (d : Fin 3 × Bool → ℚ) :
    PotentialPaths.bfStep (gaugeAdj (V := Fin 3)) w d (1, false) =
      min (d (0, true) + w (0, true) (1, false))
        (min (d (2, true) + w (2, true) (1, false)) (d (1, false))) := by
  simp [PotentialPaths.bfStep, inNeighbors_fin3_1f]

private theorem bfStep_fin3_2f (w : Fin 3 × Bool → Fin 3 × Bool → ℚ) (d : Fin 3 × Bool → ℚ) :
    PotentialPaths.bfStep (gaugeAdj (V := Fin 3)) w d (2, false) =
      min (d (0, true) + w (0, true) (2, false))
        (min (d (1, true) + w (1, true) (2, false)) (d (2, false))) := by
  simp [PotentialPaths.bfStep, inNeighbors_fin3_2f]

private theorem bfStep_fin3_0t (w : Fin 3 × Bool → Fin 3 × Bool → ℚ) (d : Fin 3 × Bool → ℚ) :
    PotentialPaths.bfStep (gaugeAdj (V := Fin 3)) w d (0, true) =
      min (d (1, false) + w (1, false) (0, true))
        (min (d (2, false) + w (2, false) (0, true)) (d (0, true))) := by
  simp [PotentialPaths.bfStep, inNeighbors_fin3_0t]

private theorem bfStep_fin3_1t (w : Fin 3 × Bool → Fin 3 × Bool → ℚ) (d : Fin 3 × Bool → ℚ) :
    PotentialPaths.bfStep (gaugeAdj (V := Fin 3)) w d (1, true) =
      min (d (0, false) + w (0, false) (1, true))
        (min (d (2, false) + w (2, false) (1, true)) (d (1, true))) := by
  simp [PotentialPaths.bfStep, inNeighbors_fin3_1t]

private theorem bfStep_fin3_2t (w : Fin 3 × Bool → Fin 3 × Bool → ℚ) (d : Fin 3 × Bool → ℚ) :
    PotentialPaths.bfStep (gaugeAdj (V := Fin 3)) w d (2, true) =
      min (d (0, false) + w (0, false) (2, true))
        (min (d (1, false) + w (1, false) (2, true)) (d (2, true))) := by
  simp [PotentialPaths.bfStep, inNeighbors_fin3_2t]

/-- The solver calculates the exact vertex potential `(1, 2, 4)` for `ex3Data` at tolerance `0`. -/
theorem example_ex3_solve :
    ∃ p : Fin 3 → ℚ, solve ex3Data 0 = some p ∧ p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 4 := by
  have hex : ∃ p : Fin 3 → ℚ, ∀ i j : Fin 3, i ≠ j → |ex3Data i j - p i - p j| ≤ 0 := by
    refine ⟨fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 4, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex3Data] <;> norm_num
  rcases (solve_some_iff_exists_rat ex3Data_symm).mpr hex with ⟨p, hsolve⟩
  have hbound := solve_sound ex3Data_symm hsolve
  have h01 : |ex3Data 0 1 - p 0 - p 1| ≤ 0 := hbound 0 1 (by decide)
  have h02 : |ex3Data 0 2 - p 0 - p 2| ≤ 0 := hbound 0 2 (by decide)
  have h12 : |ex3Data 1 2 - p 1 - p 2| ≤ 0 := hbound 1 2 (by decide)
  rw [abs_le] at h01 h02 h12
  simp only [ex3Data] at h01 h02 h12
  refine ⟨p, hsolve, ?_, ?_, ?_⟩ <;> linarith

/-- The Bellman-Ford potential for `ex3Data` at tolerance `0` gives the vertex potential `(1, 2, 4)`. -/
theorem example_ex3_bfPotential_extract :
    extractPotential
      (PotentialPaths.bfPotential (gaugeAdj (V := Fin 3)) (gaugeWeight ex3Data 0)) 0 = 1 ∧
    extractPotential
      (PotentialPaths.bfPotential (gaugeAdj (V := Fin 3)) (gaugeWeight ex3Data 0)) 1 = 2 ∧
    extractPotential
      (PotentialPaths.bfPotential (gaugeAdj (V := Fin 3)) (gaugeWeight ex3Data 0)) 2 = 4 := by
  simp only [extractPotential, PotentialPaths.bfPotential, card_prod_bool, Fintype.card_fin,
    Nat.reduceMul, Nat.reduceSub, PotentialPaths.bfIter,
    bfStep_fin3_0f, bfStep_fin3_1f, bfStep_fin3_2f,
    bfStep_fin3_0t, bfStep_fin3_1t, bfStep_fin3_2t,
    gaugeWeight, ex3Data]
  norm_num

/-- Symmetric pairwise data on `Fin 4` with value `1` on `(0, 1)` and `(2, 3)`. -/
def ex4Matching (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 1
  | 2, 3 | 3, 2 => 1
  | _, _ => 0

theorem ex4Matching_symm : ∀ i j : Fin 4, i ≠ j → ex4Matching i j = ex4Matching j i := by
  intro i j _
  fin_cases i <;> fin_cases j <;> rfl

/-- Closed walk of length `4` on `Fin 4 × Bool` with negative weight at `ε = 1 / 4`. -/
def ex4NegativeWalk :
    PotentialPaths.Walk (gaugeAdj (V := Fin 4)) (1, true) (1, true) :=
  .cons (gaugeAdj_true_false (i := (0 : Fin 4)) (j := (1 : Fin 4)) (by decide))
    (.cons (gaugeAdj_false_true (i := (0 : Fin 4)) (j := (3 : Fin 4)) (by decide))
      (.cons (gaugeAdj_true_false (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide))
        (.cons (gaugeAdj_false_true (i := (2 : Fin 4)) (j := (1 : Fin 4)) (by decide))
          (.nil (1, true)))))

theorem example_ex4_negative_walk_weight :
    ex4NegativeWalk.length = 4 ∧
    ex4NegativeWalk.weight (gaugeWeight ex4Matching (1 / 4)) = -1 := by
  constructor
  · rfl
  · simp only [ex4NegativeWalk, PotentialPaths.Walk.weight, gaugeWeight, ex4Matching]
    norm_num

/-- At tolerance `1 / 4`, `ex4Matching` has no rational or real vertex potential. -/
theorem example_ex4_infeasible :
    solve ex4Matching (1 / 4) = none ∧
    ¬ (∃ p : Fin 4 → ℝ, ∀ i j : Fin 4, i ≠ j →
      |(ex4Matching i j : ℝ) - p i - p j| ≤ ((1 / 4 : ℚ) : ℝ)) := by
  have hnone : solve ex4Matching (1 / 4) = none := by
    refine solve_eq_none_of_negative_walk ex4NegativeWalk ?_
    rw [example_ex4_negative_walk_weight.2]
    norm_num
  refine ⟨hnone, ?_⟩
  intro hex
  rcases (solve_some_iff_exists_real ex4Matching_symm).mpr hex with ⟨p, hsolve⟩
  rw [hnone] at hsolve
  cases hsolve

/-- At tolerance `1 / 2`, `ex4Matching` has a vertex potential. -/
theorem example_ex4_feasible :
    ∃ p : Fin 4 → ℚ, solve ex4Matching (1 / 2) = some p ∧
      ∀ i j : Fin 4, i ≠ j → |ex4Matching i j - p i - p j| ≤ 1 / 2 := by
  have hex : ∃ p : Fin 4 → ℚ, ∀ i j : Fin 4, i ≠ j → |ex4Matching i j - p i - p j| ≤ 1 / 2 := by
    refine ⟨fun _ => 1 / 4, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex4Matching, abs_le] <;> norm_num
  rcases (solve_some_iff_exists_rat ex4Matching_symm).mpr hex with ⟨p, hsolve⟩
  exact ⟨p, hsolve, solve_sound ex4Matching_symm hsolve⟩

/-- Symmetric pairwise data on `Fin 4` equal to `ex4Matching` plus vertex potentials. -/
def ex4Shifted (i j : Fin 4) : ℚ :=
  ex4Matching i j + (i.val : ℚ) + (j.val : ℚ)

theorem ex4Shifted_symm : ∀ i j : Fin 4, i ≠ j → ex4Shifted i j = ex4Shifted j i := by
  intro i j hij
  unfold ex4Shifted
  rw [ex4Matching_symm i j hij]
  ring

/-- Relative to `ex4Matching`, `ex4Shifted` has an exact vertex potential at tolerance `0`. -/
theorem example_ex4_relative_feasible :
    ∃ p : Fin 4 → ℚ, solveRelative ex4Shifted ex4Matching 0 = some p ∧
      ∀ i j : Fin 4, i ≠ j → |ex4Shifted i j - (ex4Matching i j + p i + p j)| ≤ 0 := by
  have hex :
      ∃ p : Fin 4 → ℚ, ∀ i j : Fin 4, i ≠ j →
        |ex4Shifted i j - (ex4Matching i j + p i + p j)| ≤ 0 := by
    refine ⟨fun i => (i.val : ℚ), ?_⟩
    intro i j _
    unfold ex4Shifted
    have heq :
        ex4Matching i j + (i.val : ℚ) + (j.val : ℚ) -
          (ex4Matching i j + (i.val : ℚ) + (j.val : ℚ)) = 0 := by
      ring
    rw [heq]
    norm_num
  rcases (solveRelative_some_iff_exists_rat ex4Shifted_symm ex4Matching_symm).mpr hex with
    ⟨p, hsolve⟩
  exact ⟨p, hsolve, solveRelative_sound ex4Shifted_symm ex4Matching_symm hsolve⟩

end Examples

end GaugePaths

#print axioms GaugePaths.isPotential_liftPotential
#print axioms GaugePaths.gaugeBound_extractPotential
#print axioms GaugePaths.solve_sound
#print axioms GaugePaths.solve_none_implies_negative_walk
#print axioms GaugePaths.solve_some_iff_exists_rat
#print axioms GaugePaths.solve_isSome_iff_exists_rat
#print axioms GaugePaths.solve_some_iff_exists_real
#print axioms GaugePaths.exists_rat_iff_exists_real
#print axioms GaugePaths.solveRelative_sound
#print axioms GaugePaths.solveRelative_none_implies_negative_walk
#print axioms GaugePaths.solveRelative_some_iff_exists_rat
#print axioms GaugePaths.solveRelative_some_iff_exists_real
#print axioms GaugePaths.example_ex3_solve
#print axioms GaugePaths.example_ex3_bfPotential_extract
#print axioms GaugePaths.example_ex4_infeasible
#print axioms GaugePaths.example_ex4_feasible
#print axioms GaugePaths.example_ex4_relative_feasible
