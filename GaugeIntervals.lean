import GaugePaths
import GaugeUltrametricCut

namespace GaugeIntervals

section Graph

variable {V : Type*}

/-- Arc weight of the difference-constraint graph for lower table `l` and upper table `u`. -/
def intervalWeight {α : Type*} [Neg α] [Zero α] (l u : V → V → α) (x y : V × Bool) : α :=
  match x.2, y.2 with
  | false, true => u x.1 y.1
  | true, false => -l y.1 x.1
  | _, _ => 0

theorem intervalWeight_false_true {α : Type*} [Neg α] [Zero α]
    (l u : V → V → α) (i j : V) :
    intervalWeight l u (i, false) (j, true) = u i j :=
  rfl

theorem intervalWeight_true_false {α : Type*} [Neg α] [Zero α]
    (l u : V → V → α) (i j : V) :
    intervalWeight l u (j, true) (i, false) = -l i j :=
  rfl

/-- Equal tolerances around `c` give `GaugePaths.gaugeWeight`. -/
theorem intervalWeight_eq_gaugeWeight {α : Type*} [AddCommGroup α]
    (c : V → V → α) (ε : α) (x y : V × Bool) :
    intervalWeight (fun i j => c i j - ε) (fun i j => c i j + ε) x y =
      GaugePaths.gaugeWeight c ε x y := by
  cases hx : x.2 <;> cases hy : y.2 <;> simp [intervalWeight, GaugePaths.gaugeWeight, hx, hy]
  abel

/-- A vertex potential in the pair intervals gives a feasible graph potential. -/
theorem isPotential_liftPotential {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {l u : V → V → α} {p : V → α}
    (hp : ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) :
    PotentialPaths.IsPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)
      (GaugePaths.liftPotential p) := by
  intro x y hxy
  rcases x with ⟨a, ba⟩
  rcases y with ⟨b, bb⟩
  rcases hxy with ⟨hab, hba⟩
  cases ba <;> cases bb
  · exact False.elim (hba rfl)
  · have hup : p a + p b ≤ u a b := (hp a b hab).2
    simp only [GaugePaths.liftPotential, intervalWeight]
    have h1 : -p a + (p a + p b) ≤ -p a + u a b := add_le_add_left hup (-p a)
    have hlhs : -p a + (p a + p b) = p b := by abel
    rw [hlhs] at h1
    exact h1
  · have hlo : l b a ≤ p b + p a := (hp b a hab.symm).1
    simp only [GaugePaths.liftPotential, intervalWeight]
    have h1 : l b a + (-p b + -l b a) ≤ (p b + p a) + (-p b + -l b a) :=
      add_le_add_right hlo (-p b + -l b a)
    have hlhs : l b a + (-p b + -l b a) = -p b := by abel
    have hrhs : (p b + p a) + (-p b + -l b a) = p a + -l b a := by abel
    rw [hlhs, hrhs] at h1
    exact h1
  · exact False.elim (hba rfl)

/-- A feasible graph potential for symmetric interval tables gives a vertex potential in the pair intervals. -/
theorem intervalBound_extractPotential {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {l u : V → V → α} {d : V × Bool → α}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i)
    (hd : PotentialPaths.IsPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u) d) :
    ∀ i j : V, i ≠ j →
      l i j ≤ GaugePaths.extractPotential d i + GaugePaths.extractPotential d j ∧
      GaugePaths.extractPotential d i + GaugePaths.extractPotential d j ≤ u i j := by
  intro i j hij
  have h1 : d (j, true) ≤ d (i, false) + u i j :=
    hd (i, false) (j, true) (GaugePaths.gaugeAdj_false_true hij)
  have h2 : d (i, true) ≤ d (j, false) + u j i :=
    hd (j, false) (i, true) (GaugePaths.gaugeAdj_false_true hij.symm)
  have h3 : d (i, false) ≤ d (j, true) + (-l i j) :=
    hd (j, true) (i, false) (GaugePaths.gaugeAdj_true_false hij)
  have h4 : d (j, false) ≤ d (i, true) + (-l j i) :=
    hd (i, true) (j, false) (GaugePaths.gaugeAdj_true_false hij.symm)
  rw [(hu i j hij).symm] at h2
  rw [(hl i j hij).symm] at h4
  unfold GaugePaths.extractPotential
  constructor <;> linarith

/-- For symmetric intervals in an ordered field, a potential exists if and only if the difference system is feasible. -/
theorem exists_potential_iff_feasible {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {l u : V → V → α}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → α, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) ↔
      PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨GaugePaths.liftPotential p, isPotential_liftPotential hp⟩
  · rintro ⟨d, hd⟩
    exact ⟨GaugePaths.extractPotential d, intervalBound_extractPotential hl hu hd⟩

end Graph

section RationalSolver

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Calculate a vertex potential for lower table `l` and upper table `u`, or return `none` when no potential exists. -/
def solve (l u : V → V → ℚ) : Option (V → ℚ) :=
  let d := PotentialPaths.bfPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)
  if PotentialPaths.isPotentialCheck (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u) d then
    some (GaugePaths.extractPotential d)
  else
    none

/-- For equal tolerances around `c`, the solver equals `GaugePaths.solve`. -/
theorem solve_eq_gaugePaths_solve (c : V → V → ℚ) (ε : ℚ) :
    solve (fun i j => c i j - ε) (fun i j => c i j + ε) = GaugePaths.solve c ε := by
  have hfun :
      intervalWeight (fun i j => c i j - ε) (fun i j => c i j + ε) =
        GaugePaths.gaugeWeight c ε := by
    funext x y
    exact intervalWeight_eq_gaugeWeight c ε x y
  unfold solve GaugePaths.solve
  rw [hfun]

/-- When `solve` returns `some p`, `p` obeys the pair interval bounds for symmetric tables. -/
theorem solve_sound {l u : V → V → ℚ} {p : V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i)
    (hsolve : solve l u = some p) :
    ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j := by
  unfold solve at hsolve
  dsimp only at hsolve
  split at hsolve
  · rename_i hcheck
    have hpot :
        PotentialPaths.IsPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)
          (PotentialPaths.bfPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)) :=
      (PotentialPaths.isPotentialCheck_eq_true_iff _ _ _).mp hcheck
    injection hsolve with hp
    subst hp
    exact intervalBound_extractPotential hl hu hpot
  · cases hsolve

/-- When `solve` returns `none`, a negative closed walk of length at most `2 * Fintype.card V` exists. -/
theorem solve_none_implies_negative_walk {l u : V → V → ℚ}
    (hnone : solve l u = none) :
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ w.weight (intervalWeight l u) < 0 := by
  unfold solve at hnone
  dsimp only at hnone
  split at hnone
  · cases hnone
  · rename_i hcheck
    have hnotpot :
        ¬ PotentialPaths.IsPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)
            (PotentialPaths.bfPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)) := by
      intro hpot
      exact hcheck ((PotentialPaths.isPotentialCheck_eq_true_iff _ _ _).mpr hpot)
    rcases PotentialPaths.bfPotential_dichotomy_rat (GaugePaths.gaugeAdj (V := V))
        (intervalWeight l u) with
      hpot | ⟨v, w, hpos, hlen, hneg⟩
    · exact False.elim (hnotpot hpot)
    · rw [GaugePaths.card_prod_bool] at hlen
      exact ⟨v, w, hpos, hlen, hneg⟩

/-- If a negative closed walk exists, `solve` returns `none`. -/
theorem solve_eq_none_of_negative_walk {l u : V → V → ℚ}
    {v : V × Bool} (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v)
    (hneg : w.weight (intervalWeight l u) < 0) :
    solve l u = none := by
  unfold solve
  dsimp only
  split
  · rename_i hcheck
    have hpot :
        PotentialPaths.IsPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)
          (PotentialPaths.bfPotential (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u)) :=
      (PotentialPaths.isPotentialCheck_eq_true_iff _ _ _).mp hcheck
    have hnonneg : 0 ≤ w.weight (intervalWeight l u) :=
      PotentialPaths.closed_walk_weight_nonneg_of_feasible ⟨_, hpot⟩ w
    exact False.elim (not_lt_of_ge hnonneg hneg)
  · rfl

/-- The solver returns `some p` if and only if a rational vertex potential exists. -/
theorem solve_some_iff_exists_rat {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℚ, solve l u = some p) ↔
      (∃ p : V → ℚ, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) := by
  constructor
  · rintro ⟨p, hsolve⟩
    exact ⟨p, solve_sound hl hu hsolve⟩
  · rintro ⟨p, hp⟩
    cases h : solve l u with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      rcases solve_none_implies_negative_walk h with ⟨v, w, _, _, hneg⟩
      have hfeas : PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := V)) (intervalWeight l u) :=
        ⟨GaugePaths.liftPotential p, isPotential_liftPotential hp⟩
      have hnonneg : 0 ≤ w.weight (intervalWeight l u) :=
        PotentialPaths.closed_walk_weight_nonneg_of_feasible hfeas w
      exact not_lt_of_ge hnonneg hneg

theorem solve_isSome_iff_exists_rat {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (solve l u).isSome ↔
      (∃ p : V → ℚ, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) :=
  Option.isSome_iff_exists.trans (solve_some_iff_exists_rat hl hu)

/-- A rational vertex potential exists if and only if no short negative closed walk exists. -/
theorem exists_rat_iff_no_negative_walk {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℚ, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ w.weight (intervalWeight l u) < 0 := by
  rw [exists_potential_iff_feasible hl hu,
    PotentialPaths.feasible_iff_no_negative_closed_walk_rat]
  unfold PotentialPaths.HasNegativeClosedWalk
  rw [GaugePaths.card_prod_bool]

end RationalSolver

section RealEquivalence

variable {V : Type*}

/-- Real casts of rational interval tables give the real cast of `intervalWeight`. -/
theorem intervalWeight_cast_real (l u : V → V → ℚ) (x y : V × Bool) :
    intervalWeight (fun i j => (l i j : ℝ)) (fun i j => (u i j : ℝ)) x y =
      ((intervalWeight l u x y : ℚ) : ℝ) := by
  cases hx : x.2 <;> cases hy : y.2 <;> simp [intervalWeight, hx, hy]

variable [Fintype V] [DecidableEq V]

/-- The rational solver returns `some p` if and only if a real vertex potential exists. -/
theorem solve_some_iff_exists_real {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℚ, solve l u = some p) ↔
      (∃ p : V → ℝ, ∀ i j : V, i ≠ j → (l i j : ℝ) ≤ p i + p j ∧ p i + p j ≤ (u i j : ℝ)) := by
  constructor
  · rintro ⟨p, hsolve⟩
    have hp := solve_sound hl hu hsolve
    refine ⟨fun i => (p i : ℝ), ?_⟩
    intro i j hij
    rcases hp i j hij with ⟨hlo, hhi⟩
    dsimp only
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · rintro ⟨p, hp⟩
    cases h : solve l u with
    | some q => exact ⟨q, rfl⟩
    | none =>
      exfalso
      rcases solve_none_implies_negative_walk h with ⟨v, w, _, _, hneg⟩
      have hfeas :
          PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := V))
            (intervalWeight (fun i j => (l i j : ℝ)) (fun i j => (u i j : ℝ))) :=
        ⟨GaugePaths.liftPotential p, isPotential_liftPotential hp⟩
      have hnonneg :
          0 ≤ w.weight (intervalWeight (fun i j => (l i j : ℝ)) (fun i j => (u i j : ℝ))) :=
        PotentialPaths.closed_walk_weight_nonneg_of_feasible hfeas w
      have hcast :
          w.weight (intervalWeight (fun i j => (l i j : ℝ)) (fun i j => (u i j : ℝ))) =
            ((w.weight (intervalWeight l u) : ℚ) : ℝ) := by
        have hfun :
            intervalWeight (fun i j => (l i j : ℝ)) (fun i j => (u i j : ℝ)) =
              fun a b => ((intervalWeight l u a b : ℚ) : ℝ) := by
          funext a b
          exact intervalWeight_cast_real l u a b
        rw [hfun]
        exact GaugePaths.walk_weight_cast_real (intervalWeight l u) w
      rw [hcast] at hnonneg
      have hqnonneg : 0 ≤ w.weight (intervalWeight l u) := Rat.cast_nonneg.mp hnonneg
      exact not_lt_of_ge hqnonneg hneg

/-- For symmetric rational tables, a rational vertex potential exists if and only if a real vertex potential exists. -/
theorem exists_rat_iff_exists_real {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℚ, ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) ↔
      (∃ p : V → ℝ, ∀ i j : V, i ≠ j → (l i j : ℝ) ≤ p i + p j ∧ p i + p j ≤ (u i j : ℝ)) :=
  (solve_some_iff_exists_rat hl hu).symm.trans (solve_some_iff_exists_real hl hu)

/-- A real vertex potential exists if and only if no short negative closed walk exists. -/
theorem exists_real_iff_no_negative_walk {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j → (l i j : ℝ) ≤ p i + p j ∧ p i + p j ≤ (u i j : ℝ)) ↔
      ¬ ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
          1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ w.weight (intervalWeight l u) < 0 :=
  (exists_rat_iff_exists_real hl hu).symm.trans (exists_rat_iff_no_negative_walk hl hu)

/-- The solver gives a valid rational potential or detects infeasibility. In the second case a short negative walk excludes all real potentials. -/
theorem solve_dichotomy {l u : V → V → ℚ}
    (hl : ∀ i j : V, i ≠ j → l i j = l j i)
    (hu : ∀ i j : V, i ≠ j → u i j = u j i) :
    (∃ p : V → ℚ, solve l u = some p ∧
      ∀ i j : V, i ≠ j → l i j ≤ p i + p j ∧ p i + p j ≤ u i j) ∨
    (solve l u = none ∧
      (¬ ∃ p : V → ℝ, ∀ i j : V, i ≠ j → (l i j : ℝ) ≤ p i + p j ∧ p i + p j ≤ (u i j : ℝ)) ∧
      ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
        1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧ w.weight (intervalWeight l u) < 0) := by
  cases h : solve l u with
  | some p =>
    exact Or.inl ⟨p, rfl, solve_sound hl hu h⟩
  | none =>
    refine Or.inr ⟨rfl, ?_, solve_none_implies_negative_walk h⟩
    intro hex
    rcases (solve_some_iff_exists_real hl hu).mpr hex with ⟨p, hp⟩
    rw [h] at hp
    cases hp

end RealEquivalence

section UltrametricApproximation

variable {V : Type*}

/-- Lower interval bound for `p i + p j` from cost `c`, target `U`, and lower error `eLo`. -/
def approxLower {α : Type*} [AddGroup α] (c U eLo : V → V → α) (i j : V) : α :=
  U i j - c i j + eLo i j

/-- Upper interval bound for `p i + p j` from cost `c`, target `U`, and upper error `eHi`. -/
def approxUpper {α : Type*} [AddGroup α] (c U eHi : V → V → α) (i j : V) : α :=
  U i j - c i j + eHi i j

theorem approxLower_symm {α : Type*} [AddGroup α] {c U eLo : V → V → α}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i)
    (hLo : ∀ i j : V, i ≠ j → eLo i j = eLo j i) :
    ∀ i j : V, i ≠ j → approxLower c U eLo i j = approxLower c U eLo j i := by
  intro i j hij
  unfold approxLower
  rw [hc i j hij, hU i j hij, hLo i j hij]

theorem approxUpper_symm {α : Type*} [AddGroup α] {c U eHi : V → V → α}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i)
    (hHi : ∀ i j : V, i ≠ j → eHi i j = eHi j i) :
    ∀ i j : V, i ≠ j → approxUpper c U eHi i j = approxUpper c U eHi j i := by
  intro i j hij
  unfold approxUpper
  rw [hc i j hij, hU i j hij, hHi i j hij]

variable [Fintype V] [DecidableEq V]

/-- The potential keeps `c i j + p i + p j - U i j` between `eLo i j` and `eHi i j`. -/
def solveUltrametricApprox (c U eLo eHi : V → V → ℚ) : Option (V → ℚ) :=
  solve (approxLower c U eLo) (approxUpper c U eHi)

/-- When `solveUltrametricApprox` returns `some p`, the shifted cost stays in `[eLo, eHi]` relative to `U`. -/
theorem solveUltrametricApprox_sound {c U eLo eHi : V → V → ℚ} {p : V → ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i)
    (hLo : ∀ i j : V, i ≠ j → eLo i j = eLo j i)
    (hHi : ∀ i j : V, i ≠ j → eHi i j = eHi j i)
    (hsolve : solveUltrametricApprox c U eLo eHi = some p) :
    ∀ i j : V, i ≠ j →
      eLo i j ≤ c i j + p i + p j - U i j ∧ c i j + p i + p j - U i j ≤ eHi i j := by
  have hbound :=
    solve_sound (approxLower_symm hc hU hLo) (approxUpper_symm hc hU hHi) hsolve
  intro i j hij
  rcases hbound i j hij with ⟨h1, h2⟩
  unfold approxLower at h1
  unfold approxUpper at h2
  constructor <;> linarith

/-- When `solveUltrametricApprox` returns `none`, a short negative closed walk exists. -/
theorem solveUltrametricApprox_none_implies_negative_walk {c U eLo eHi : V → V → ℚ}
    (hnone : solveUltrametricApprox c U eLo eHi = none) :
    ∃ (v : V × Bool) (w : PotentialPaths.Walk (GaugePaths.gaugeAdj (V := V)) v v),
      1 ≤ w.length ∧ w.length ≤ 2 * Fintype.card V ∧
      w.weight (intervalWeight (approxLower c U eLo) (approxUpper c U eHi)) < 0 :=
  solve_none_implies_negative_walk hnone

/-- The ultrametric approximation solver returns `some p` if and only if a rational potential exists. -/
theorem solveUltrametricApprox_some_iff_exists_rat {c U eLo eHi : V → V → ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i)
    (hLo : ∀ i j : V, i ≠ j → eLo i j = eLo j i)
    (hHi : ∀ i j : V, i ≠ j → eHi i j = eHi j i) :
    (∃ p : V → ℚ, solveUltrametricApprox c U eLo eHi = some p) ↔
      (∃ p : V → ℚ, ∀ i j : V, i ≠ j →
        eLo i j ≤ c i j + p i + p j - U i j ∧ c i j + p i + p j - U i j ≤ eHi i j) := by
  have hiff :=
    solve_some_iff_exists_rat (approxLower_symm hc hU hLo) (approxUpper_symm hc hU hHi)
  refine hiff.trans ?_
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, fun i j hij => ?_⟩
  · rcases hp i j hij with ⟨h1, h2⟩
    unfold approxLower at h1
    unfold approxUpper at h2
    constructor <;> linarith
  · rcases hp i j hij with ⟨h1, h2⟩
    unfold approxLower approxUpper
    constructor <;> linarith

/-- The ultrametric approximation solver returns `some p` if and only if a real potential exists. -/
theorem solveUltrametricApprox_some_iff_exists_real {c U eLo eHi : V → V → ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i)
    (hLo : ∀ i j : V, i ≠ j → eLo i j = eLo j i)
    (hHi : ∀ i j : V, i ≠ j → eHi i j = eHi j i) :
    (∃ p : V → ℚ, solveUltrametricApprox c U eLo eHi = some p) ↔
      (∃ p : V → ℝ, ∀ i j : V, i ≠ j →
        (eLo i j : ℝ) ≤ (c i j : ℝ) + p i + p j - (U i j : ℝ) ∧
        (c i j : ℝ) + p i + p j - (U i j : ℝ) ≤ (eHi i j : ℝ)) := by
  have hiff :=
    solve_some_iff_exists_real (approxLower_symm hc hU hLo) (approxUpper_symm hc hU hHi)
  refine hiff.trans ?_
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, fun i j hij => ?_⟩
  · rcases hp i j hij with ⟨h1, h2⟩
    unfold approxLower at h1
    unfold approxUpper at h2
    push_cast at h1 h2
    constructor <;> linarith
  · rcases hp i j hij with ⟨h1, h2⟩
    unfold approxLower approxUpper
    push_cast
    constructor <;> linarith

/-- For rational inputs, a rational approximation potential exists if and only if a real one exists. -/
theorem ultrametricApprox_exists_rat_iff_exists_real {c U eLo eHi : V → V → ℚ}
    (hc : ∀ i j : V, i ≠ j → c i j = c j i)
    (hU : ∀ i j : V, i ≠ j → U i j = U j i)
    (hLo : ∀ i j : V, i ≠ j → eLo i j = eLo j i)
    (hHi : ∀ i j : V, i ≠ j → eHi i j = eHi j i) :
    (∃ p : V → ℚ, ∀ i j : V, i ≠ j →
      eLo i j ≤ c i j + p i + p j - U i j ∧ c i j + p i + p j - U i j ≤ eHi i j) ↔
    (∃ p : V → ℝ, ∀ i j : V, i ≠ j →
      (eLo i j : ℝ) ≤ (c i j : ℝ) + p i + p j - (U i j : ℝ) ∧
      (c i j : ℝ) + p i + p j - (U i j : ℝ) ≤ (eHi i j : ℝ)) :=
  (solveUltrametricApprox_some_iff_exists_rat hc hU hLo hHi).symm.trans
    (solveUltrametricApprox_some_iff_exists_real hc hU hLo hHi)

/-- A solved asymmetric approximation of a target ultrametric gives two crossings for each optimal tour. -/
theorem solveUltrametricApprox_every_optimum_all_cuts
    (c U eLo eHi : V → V → ℚ) (lo : ℚ) (p : V → ℚ)
    (hc : ∀ i j : V, c i j = c j i)
    (hU_diag : ∀ i : V, U i i = 0)
    (hU_symm : ∀ i j : V, U i j = U j i)
    (hU_tri : ∀ x y z : V, U x z ≤ max (U x y) (U y z))
    (hLo_symm : ∀ i j : V, i ≠ j → eLo i j = eLo j i)
    (hHi_symm : ∀ i j : V, i ≠ j → eHi i j = eHi j i)
    (hLo_ge : ∀ i j : V, i ≠ j → lo ≤ eLo i j)
    (hsolve : solveUltrametricApprox c U eLo eHi = some p)
    (cuts : (V → Bool) → Prop) (r : V) (tour : List V) (ht : TSPRealTours.IsTour r tour)
    (cert : ∀ s, cuts s → (∃ v, s v = false) ∧ (∃ v, s v = true) ∧
      ∃ h A B : ℝ, A + B < h ∧
        (∀ i j, s i = true → s j = true → (U i j : ℝ) ≤ h) ∧
        (∀ i j, s i = false → s j = true → h ≤ (U i j : ℝ)) ∧
        (∀ i j, s i = true → s j = true → i ≠ j → (U i j : ℝ) + (eHi i j : ℝ) - (lo : ℝ) ≤ A) ∧
        (∀ i j, s i = false → s j = false → i ≠ j → (eHi i j : ℝ) - (lo : ℝ) ≤ B))
    (opt : ∀ l, TSPRealTours.IsTour r l →
      TSPRealTours.pathCost (fun i j => (c i j : ℝ)) r tour r ≤
        TSPRealTours.pathCost (fun i j => (c i j : ℝ)) r l r) :
    ∀ s, cuts s → SelectedCutTours.crossing s r tour r = 2 := by
  intro s hs
  obtain ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, h, A, B, hAB, hUI, hUL, hIC, hOR⟩ := cert s hs
  have hne : ∃ v : V, v ≠ r := by
    by_cases h0 : v₀ = r
    · refine ⟨v₁, fun h1 => ?_⟩
      rw [h0] at hv₀
      rw [h1] at hv₁
      rw [hv₀] at hv₁
      cases hv₁
    · exact ⟨v₀, h0⟩
  let cR : V → V → ℝ := fun i j => (c i j : ℝ)
  let UR : V → V → ℝ := fun i j => (U i j : ℝ)
  let q : V → ℝ := fun v => (p v : ℝ) - (lo : ℝ) / 2
  have happrox :=
    solveUltrametricApprox_sound (fun i j _ => hc i j) (fun i j _ => hU_symm i j)
      hLo_symm hHi_symm hsolve
  have hrew :
      ∀ i j : V, i ≠ j →
        UR i j ≤ GaugeUltrametricCut.reweight cR q i j ∧
        GaugeUltrametricCut.reweight cR q i j - UR i j ≤ (eHi i j : ℝ) - (lo : ℝ) := by
    intro i j hij
    rcases happrox i j hij with ⟨h1, h2⟩
    have hlo_ij : (lo : ℝ) ≤ (eLo i j : ℝ) := by exact_mod_cast hLo_ge i j hij
    have h1R : (eLo i j : ℝ) ≤ cR i j + (p i : ℝ) + (p j : ℝ) - UR i j := by
      simpa [cR, UR] using (show ((eLo i j : ℚ) : ℝ) ≤ ((c i j + p i + p j - U i j : ℚ) : ℝ) by
        exact_mod_cast h1)
    have h2R : cR i j + (p i : ℝ) + (p j : ℝ) - UR i j ≤ (eHi i j : ℝ) := by
      simpa [cR, UR] using (show ((c i j + p i + p j - U i j : ℚ) : ℝ) ≤ ((eHi i j : ℚ) : ℝ) by
        exact_mod_cast h2)
    have hqeq :
        GaugeUltrametricCut.reweight cR q i j = cR i j + (p i : ℝ) + (p j : ℝ) - (lo : ℝ) := by
      simp only [GaugeUltrametricCut.reweight, q]
      ring
    rw [hqeq]
    exact ⟨by linarith, by linarith⟩
  have hrew_symm :
      ∀ i j : V,
        GaugeUltrametricCut.reweightOffDiag cR q i j =
          GaugeUltrametricCut.reweightOffDiag cR q j i := by
    intro i j
    by_cases hij : i = j
    · simp [GaugeUltrametricCut.reweightOffDiag, hij]
    · simp only [GaugeUltrametricCut.reweightOffDiag, GaugeUltrametricCut.reweight,
        if_neg hij, if_neg (Ne.symm hij), cR]
      have hcij : (c i j : ℝ) = (c j i : ℝ) := by exact_mod_cast hc i j
      rw [hcij]
      ring
  have hUR_tri : UltrametricOutsideCut.StrongTriangle UR := by
    intro x y z
    simpa [UR] using (show ((U x z : ℚ) : ℝ) ≤ ((max (U x y) (U y z) : ℚ) : ℝ) by
      exact_mod_cast hU_tri x y z)
  have hUR_symm : ∀ i j : V, UR i j = UR j i := by
    intro i j
    exact congrArg (Rat.cast : ℚ → ℝ) (hU_symm i j)
  have hlower : ∀ i j : V, UR i j ≤ GaugeUltrametricCut.reweightOffDiag cR q i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [GaugeUltrametricCut.reweightOffDiag, UR, hU_diag]
    · simp only [GaugeUltrametricCut.reweightOffDiag, if_neg hij]
      exact (hrew i j hij).1
  have hall :=
    UltrametricUnanchoredCut.every_optimum_all_cuts
      (GaugeUltrametricCut.reweightOffDiag cR q) UR
      hrew_symm hUR_tri hUR_symm hlower
      (fun t => t = s) r tour ht
      (by
        intro t ht_eq
        subst ht_eq
        refine ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, h, A, B, hAB, hUI, hUL, ?_, ?_⟩
        · intro i j hi hj hij
          simp only [GaugeUltrametricCut.reweightOffDiag, if_neg hij]
          have hbound := (hrew i j hij).2
          have hA := hIC i j hi hj hij
          linarith
        · intro i j hi hj hij
          simp only [GaugeUltrametricCut.reweightOffDiag, if_neg hij]
          exact le_trans (hrew i j hij).2 (hOR i j hi hj hij))
      (GaugeUltrametricCut.opt_reweightOffDiag cR q r hne tour ht opt)
  exact hall s rfl

end UltrametricApproximation

section Examples

/-- Zero-diagonal target ultrametric on `Fin 4` with clusters `{0, 1}` and `{2, 3}`. -/
def ex4Ultrametric (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 2
  | _, _ => 6

theorem ex4Ultrametric_diag : ∀ i : Fin 4, ex4Ultrametric i i = 0 := by
  intro i
  fin_cases i <;> rfl

theorem ex4Ultrametric_symm : ∀ i j : Fin 4, ex4Ultrametric i j = ex4Ultrametric j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem ex4Ultrametric_tri :
    ∀ x y z : Fin 4, ex4Ultrametric x z ≤ max (ex4Ultrametric x y) (ex4Ultrametric y z) := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [ex4Ultrametric]

/-- Hidden vertex potential `(1, 2, 3, 5)` on `Fin 4`. -/
def ex4HiddenPot (i : Fin 4) : ℚ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 5

/-- Asymmetric pair-specific noise relative to `ex4Ultrametric`. -/
def ex4Noise (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 1 / 2
  | 2, 3 | 3, 2 => 3 / 2
  | 0, 2 | 2, 0 => 12
  | 1, 3 | 3, 1 => 12
  | _, _ => 0

theorem ex4Noise_symm : ∀ i j : Fin 4, ex4Noise i j = ex4Noise j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Symmetric cost table on `Fin 4` shifted by `-ex4HiddenPot` with asymmetric across-cut excess. -/
def ex4AsymCost (i j : Fin 4) : ℚ :=
  if i = j then 0
  else ex4Ultrametric i j + ex4Noise i j - ex4HiddenPot i - ex4HiddenPot j

theorem ex4AsymCost_symm : ∀ i j : Fin 4, ex4AsymCost i j = ex4AsymCost j i := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rfl
  · simp only [ex4AsymCost, if_neg hij, if_neg (Ne.symm hij)]
    rw [ex4Ultrametric_symm i j, ex4Noise_symm i j]
    ring

/-- Zero lower error table on `Fin 4`. -/
def ex4ErrLo (_ _ : Fin 4) : ℚ := 0

/-- The upper error table permits more slack across the cut than on each side. -/
def ex4ErrHi (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
  | 0, 1 | 1, 0 => 1
  | 2, 3 | 3, 2 => 2
  | _, _ => 20

/-- Upper error table with an across-cut bound of `2`. -/
def ex4ErrHiTight (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
  | 0, 1 | 1, 0 => 1
  | _, _ => 2

theorem ex4ErrLo_symm : ∀ i j : Fin 4, i ≠ j → ex4ErrLo i j = ex4ErrLo j i := by
  intro _ _ _
  rfl

theorem ex4ErrHi_symm : ∀ i j : Fin 4, i ≠ j → ex4ErrHi i j = ex4ErrHi j i := by
  intro i j _
  fin_cases i <;> fin_cases j <;> rfl

theorem ex4ErrHiTight_symm : ∀ i j : Fin 4, i ≠ j → ex4ErrHiTight i j = ex4ErrHiTight j i := by
  intro i j _
  fin_cases i <;> fin_cases j <;> rfl

/-- Cluster cut between `{0, 1}` and `{2, 3}`. -/
def ex4ClusterCut (i : Fin 4) : Bool :=
  decide (i.val < 2)

-- The rational solver returns a potential for `ex4AsymCost` and `ex4ErrHi`.
#guard (solveUltrametricApprox ex4AsymCost ex4Ultrametric ex4ErrLo ex4ErrHi).isSome

-- The rational solver returns `none` when the across-cut upper error is `2`.
#guard (solveUltrametricApprox ex4AsymCost ex4Ultrametric ex4ErrLo ex4ErrHiTight).isNone

private theorem ex4_noise_in_err :
    ∀ i j : Fin 4, i ≠ j → ex4ErrLo i j ≤ ex4Noise i j ∧ ex4Noise i j ≤ ex4ErrHi i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ex4ErrLo, ex4ErrHi, ex4Noise] <;> norm_num

private theorem ex4_cluster_UI :
    ∀ i j : Fin 4, ex4ClusterCut i = true → ex4ClusterCut j = true →
      ex4Ultrametric i j ≤ 6 := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> norm_num [ex4ClusterCut, ex4Ultrametric] at hi hj ⊢

private theorem ex4_cluster_UL :
    ∀ i j : Fin 4, ex4ClusterCut i = false → ex4ClusterCut j = true →
      6 ≤ ex4Ultrametric i j := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> norm_num [ex4ClusterCut, ex4Ultrametric] at hi hj ⊢

private theorem ex4_cluster_IC :
    ∀ i j : Fin 4, ex4ClusterCut i = true → ex4ClusterCut j = true → i ≠ j →
      ex4Ultrametric i j + ex4ErrHi i j ≤ 3 := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j <;>
    simp_all [ex4ClusterCut, ex4Ultrametric, ex4ErrHi] <;> norm_num

private theorem ex4_cluster_OR :
    ∀ i j : Fin 4, ex4ClusterCut i = false → ex4ClusterCut j = false → i ≠ j →
      ex4ErrHi i j ≤ 2 := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j <;> simp_all [ex4ClusterCut, ex4ErrHi]

/-- For `ex4AsymCost`, `solveUltrametricApprox` returns a potential and gives two crossings of `ex4ClusterCut`. -/
theorem example_ex4_ultrametric_feasible_and_cut :
    (∃ p : Fin 4 → ℚ,
      solveUltrametricApprox ex4AsymCost ex4Ultrametric ex4ErrLo ex4ErrHi = some p ∧
      ∀ i j : Fin 4, i ≠ j →
        ex4ErrLo i j ≤ ex4AsymCost i j + p i + p j - ex4Ultrametric i j ∧
        ex4AsymCost i j + p i + p j - ex4Ultrametric i j ≤ ex4ErrHi i j) ∧
    (∀ (r : Fin 4) (tour : List (Fin 4)),
      TSPRealTours.IsTour r tour →
      (∀ l, TSPRealTours.IsTour r l →
        TSPRealTours.pathCost (fun i j => (ex4AsymCost i j : ℝ)) r tour r ≤
          TSPRealTours.pathCost (fun i j => (ex4AsymCost i j : ℝ)) r l r) →
      SelectedCutTours.crossing ex4ClusterCut r tour r = 2) := by
  have hex :
      ∃ p : Fin 4 → ℚ, ∀ i j : Fin 4, i ≠ j →
        ex4ErrLo i j ≤ ex4AsymCost i j + p i + p j - ex4Ultrametric i j ∧
        ex4AsymCost i j + p i + p j - ex4Ultrametric i j ≤ ex4ErrHi i j := by
    refine ⟨ex4HiddenPot, ?_⟩
    intro i j hij
    have hdiff :
        ex4AsymCost i j + ex4HiddenPot i + ex4HiddenPot j - ex4Ultrametric i j = ex4Noise i j := by
      simp only [ex4AsymCost, if_neg hij]
      ring
    rw [hdiff]
    exact ex4_noise_in_err i j hij
  rcases (solveUltrametricApprox_some_iff_exists_rat
      (fun i j _ => ex4AsymCost_symm i j) (fun i j _ => ex4Ultrametric_symm i j)
      ex4ErrLo_symm ex4ErrHi_symm).mpr hex with ⟨p, hsolve⟩
  refine ⟨⟨p, hsolve, solveUltrametricApprox_sound
      (fun i j _ => ex4AsymCost_symm i j) (fun i j _ => ex4Ultrametric_symm i j)
      ex4ErrLo_symm ex4ErrHi_symm hsolve⟩, ?_⟩
  intro r tour ht opt
  have hall :=
    solveUltrametricApprox_every_optimum_all_cuts
      ex4AsymCost ex4Ultrametric ex4ErrLo ex4ErrHi 0 p
      ex4AsymCost_symm ex4Ultrametric_diag ex4Ultrametric_symm ex4Ultrametric_tri
      ex4ErrLo_symm ex4ErrHi_symm (fun _ _ _ => le_rfl) hsolve
      (fun s => s = ex4ClusterCut) r tour ht
      (by
        intro s hs
        subst hs
        refine ⟨⟨2, rfl⟩, ⟨0, rfl⟩, 6, 3, 2, by norm_num, ?_, ?_, ?_, ?_⟩
        · intro i j hi hj
          exact_mod_cast ex4_cluster_UI i j hi hj
        · intro i j hi hj
          exact_mod_cast ex4_cluster_UL i j hi hj
        · intro i j hi hj hij
          have hq : ((ex4Ultrametric i j + ex4ErrHi i j : ℚ) : ℝ) ≤ (3 : ℝ) := by
            exact_mod_cast ex4_cluster_IC i j hi hj hij
          push_cast at hq ⊢
          linarith
        · intro i j hi hj hij
          have hq : (ex4ErrHi i j : ℝ) ≤ (2 : ℝ) := by
            exact_mod_cast ex4_cluster_OR i j hi hj hij
          push_cast
          linarith)
      opt
  exact hall ex4ClusterCut rfl

/-- Closed walk of length `4` on `Fin 4 × Bool` with negative weight for `ex4ErrHiTight`. -/
def ex4AsymNegativeWalk :
    PotentialPaths.Walk (GaugePaths.gaugeAdj (V := Fin 4)) (0, false) (0, false) :=
  .cons (GaugePaths.gaugeAdj_false_true (i := (0 : Fin 4)) (j := (2 : Fin 4)) (by decide))
    (.cons (GaugePaths.gaugeAdj_true_false (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide))
      (.cons (GaugePaths.gaugeAdj_false_true (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide))
        (.cons (GaugePaths.gaugeAdj_true_false (i := (0 : Fin 4)) (j := (3 : Fin 4)) (by decide))
          (.nil (0, false)))))

/-- With `ex4ErrHiTight`, `ex4AsymNegativeWalk` has weight `-20`, and no real potential exists. -/
theorem example_ex4_ultrametric_infeasible :
    ex4AsymNegativeWalk.length = 4 ∧
    ex4AsymNegativeWalk.weight
      (intervalWeight (approxLower ex4AsymCost ex4Ultrametric ex4ErrLo)
        (approxUpper ex4AsymCost ex4Ultrametric ex4ErrHiTight)) = -20 ∧
    solveUltrametricApprox ex4AsymCost ex4Ultrametric ex4ErrLo ex4ErrHiTight = none ∧
    ¬ (∃ p : Fin 4 → ℝ, ∀ i j : Fin 4, i ≠ j →
      (ex4ErrLo i j : ℝ) ≤ (ex4AsymCost i j : ℝ) + p i + p j - (ex4Ultrametric i j : ℝ) ∧
      (ex4AsymCost i j : ℝ) + p i + p j - (ex4Ultrametric i j : ℝ) ≤
        (ex4ErrHiTight i j : ℝ)) := by
  have hwt :
      ex4AsymNegativeWalk.weight
        (intervalWeight (approxLower ex4AsymCost ex4Ultrametric ex4ErrLo)
          (approxUpper ex4AsymCost ex4Ultrametric ex4ErrHiTight)) = -20 := by
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have hv3 : (3 : Fin 4).val = 3 := rfl
    simp only [ex4AsymNegativeWalk, PotentialPaths.Walk.weight, intervalWeight,
      approxLower, approxUpper, ex4AsymCost, if_neg h02, if_neg h12, if_neg h13, if_neg h03,
      ex4Ultrametric, ex4Noise, ex4HiddenPot, ex4ErrLo, ex4ErrHiTight,
      Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
    norm_num
  have hnone :
      solveUltrametricApprox ex4AsymCost ex4Ultrametric ex4ErrLo ex4ErrHiTight = none := by
    refine solve_eq_none_of_negative_walk ex4AsymNegativeWalk ?_
    rw [hwt]
    norm_num
  refine ⟨rfl, hwt, hnone, ?_⟩
  intro hex
  rcases (solveUltrametricApprox_some_iff_exists_real
      (fun i j _ => ex4AsymCost_symm i j) (fun i j _ => ex4Ultrametric_symm i j)
      ex4ErrLo_symm ex4ErrHiTight_symm).mpr hex with ⟨p, hsolve⟩
  rw [hnone] at hsolve
  cases hsolve

/-- Asymmetric upper table on `Fin 4` built from `y i + x j` with `x = (1, 0, 1, 0)` and `y = (0, 1, 0, 1)`. -/
def asymUpperEx (i j : Fin 4) : ℚ :=
  (if i.val % 2 = 1 then 1 else 0) + (if j.val % 2 = 0 then 1 else 0)

/-- Symmetric lower table on `Fin 4` equal to the pairwise minimum of `asymUpperEx`. -/
def symLowerEx (i j : Fin 4) : ℚ :=
  min (asymUpperEx i j) (asymUpperEx j i)

theorem symLowerEx_symm : ∀ i j : Fin 4, i ≠ j → symLowerEx i j = symLowerEx j i := by
  intro i j _
  unfold symLowerEx
  exact min_comm _ _

/-- Without symmetry of `u`, the difference system on `V × Bool` can be feasible with no vertex potential. -/
theorem example_asymmetric_upper_needs_symmetry :
    PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := Fin 4))
      (intervalWeight symLowerEx asymUpperEx) ∧
    ¬ ∃ p : Fin 4 → ℝ, ∀ i j : Fin 4, i ≠ j →
      (symLowerEx i j : ℝ) ≤ p i + p j ∧ p i + p j ≤ (asymUpperEx i j : ℝ) := by
  constructor
  · refine ⟨fun v =>
      match v.2 with
      | true => if v.1.val % 2 = 0 then 1 else 0
      | false => -(if v.1.val % 2 = 1 then 1 else 0), ?_⟩
    intro x y hxy
    rcases x with ⟨a, ba⟩
    rcases y with ⟨b, bb⟩
    fin_cases a <;> fin_cases b <;> cases ba <;> cases bb <;>
      simp_all [GaugePaths.gaugeAdj, intervalWeight, symLowerEx, asymUpperEx]
  · rintro ⟨p, hp⟩
    have hv3 : (3 : Fin 4).val = 3 := rfl
    have hv01 : asymUpperEx 0 1 = 0 := by
      simp only [asymUpperEx, Fin.val_zero, Fin.val_one]
      norm_num
    have hv23 : asymUpperEx 2 3 = 0 := by
      simp only [asymUpperEx, Fin.val_two, hv3]
      norm_num
    have hv02 : symLowerEx 0 2 = 1 := by
      simp only [symLowerEx, asymUpperEx, Fin.val_zero, Fin.val_two]
      norm_num
    have hv13 : symLowerEx 1 3 = 1 := by
      simp only [symLowerEx, asymUpperEx, Fin.val_one, hv3]
      norm_num
    have h01 : p 0 + p 1 ≤ (asymUpperEx 0 1 : ℝ) := (hp 0 1 (by decide)).2
    have h23 : p 2 + p 3 ≤ (asymUpperEx 2 3 : ℝ) := (hp 2 3 (by decide)).2
    have h02 : (symLowerEx 0 2 : ℝ) ≤ p 0 + p 2 := (hp 0 2 (by decide)).1
    have h13 : (symLowerEx 1 3 : ℝ) ≤ p 1 + p 3 := (hp 1 3 (by decide)).1
    rw [hv01] at h01
    rw [hv23] at h23
    rw [hv02] at h02
    rw [hv13] at h13
    norm_num at h01 h23 h02 h13
    linarith

/-- Without symmetry of `l`, the difference system on `V × Bool` can be feasible with no vertex potential. -/
theorem example_asymmetric_lower_needs_symmetry :
    PotentialPaths.Feasible (GaugePaths.gaugeAdj (V := Fin 4))
      (intervalWeight (fun i j => -asymUpperEx i j) (fun i j => -symLowerEx i j)) ∧
    ¬ ∃ p : Fin 4 → ℝ, ∀ i j : Fin 4, i ≠ j →
      ((-asymUpperEx i j : ℚ) : ℝ) ≤ p i + p j ∧
      p i + p j ≤ ((-symLowerEx i j : ℚ) : ℝ) := by
  constructor
  · refine ⟨fun v =>
      match v.2 with
      | true => -(if v.1.val % 2 = 0 then 1 else 0)
      | false => if v.1.val % 2 = 1 then 1 else 0, ?_⟩
    intro x y hxy
    rcases x with ⟨a, ba⟩
    rcases y with ⟨b, bb⟩
    fin_cases a <;> fin_cases b <;> cases ba <;> cases bb <;>
      simp_all [GaugePaths.gaugeAdj, intervalWeight, symLowerEx, asymUpperEx]
  · rintro ⟨p, hp⟩
    have hv3 : (3 : Fin 4).val = 3 := rfl
    have hv01 : asymUpperEx 0 1 = 0 := by
      simp only [asymUpperEx, Fin.val_zero, Fin.val_one]
      norm_num
    have hv23 : asymUpperEx 2 3 = 0 := by
      simp only [asymUpperEx, Fin.val_two, hv3]
      norm_num
    have hv02 : symLowerEx 0 2 = 1 := by
      simp only [symLowerEx, asymUpperEx, Fin.val_zero, Fin.val_two]
      norm_num
    have hv13 : symLowerEx 1 3 = 1 := by
      simp only [symLowerEx, asymUpperEx, Fin.val_one, hv3]
      norm_num
    have h01 : ((-asymUpperEx 0 1 : ℚ) : ℝ) ≤ p 0 + p 1 := (hp 0 1 (by decide)).1
    have h23 : ((-asymUpperEx 2 3 : ℚ) : ℝ) ≤ p 2 + p 3 := (hp 2 3 (by decide)).1
    have h02 : p 0 + p 2 ≤ ((-symLowerEx 0 2 : ℚ) : ℝ) := (hp 0 2 (by decide)).2
    have h13 : p 1 + p 3 ≤ ((-symLowerEx 1 3 : ℚ) : ℝ) := (hp 1 3 (by decide)).2
    rw [hv01] at h01
    rw [hv23] at h23
    rw [hv02] at h02
    rw [hv13] at h13
    norm_num at h01 h23 h02 h13
    linarith

end Examples

end GaugeIntervals

#print axioms GaugeIntervals.intervalWeight_eq_gaugeWeight
#print axioms GaugeIntervals.isPotential_liftPotential
#print axioms GaugeIntervals.intervalBound_extractPotential
#print axioms GaugeIntervals.exists_potential_iff_feasible
#print axioms GaugeIntervals.solve_eq_gaugePaths_solve
#print axioms GaugeIntervals.solve_sound
#print axioms GaugeIntervals.solve_none_implies_negative_walk
#print axioms GaugeIntervals.solve_eq_none_of_negative_walk
#print axioms GaugeIntervals.solve_some_iff_exists_rat
#print axioms GaugeIntervals.solve_isSome_iff_exists_rat
#print axioms GaugeIntervals.exists_rat_iff_no_negative_walk
#print axioms GaugeIntervals.solve_some_iff_exists_real
#print axioms GaugeIntervals.exists_rat_iff_exists_real
#print axioms GaugeIntervals.exists_real_iff_no_negative_walk
#print axioms GaugeIntervals.solve_dichotomy
#print axioms GaugeIntervals.solveUltrametricApprox_sound
#print axioms GaugeIntervals.solveUltrametricApprox_none_implies_negative_walk
#print axioms GaugeIntervals.solveUltrametricApprox_some_iff_exists_rat
#print axioms GaugeIntervals.solveUltrametricApprox_some_iff_exists_real
#print axioms GaugeIntervals.ultrametricApprox_exists_rat_iff_exists_real
#print axioms GaugeIntervals.solveUltrametricApprox_every_optimum_all_cuts
#print axioms GaugeIntervals.example_ex4_ultrametric_feasible_and_cut
#print axioms GaugeIntervals.example_ex4_ultrametric_infeasible
#print axioms GaugeIntervals.example_asymmetric_upper_needs_symmetry
#print axioms GaugeIntervals.example_asymmetric_lower_needs_symmetry
