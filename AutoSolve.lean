import FindDefect

namespace TourDecomposition.AutoSolve
open Finset TreeBalance TSPRealTours
open TourDecomposition.FindDefect

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The input test covers the tree labels, vertex set and cost symmetry. -/
def validInput (T : BinTree V) (q : V → V → ℚ) : Bool :=
  distinctLeaves T && decide (T.leaves = univ) && decide (∀ u v, q u v = q v u)

theorem validInput_iff (T : BinTree V) (q : V → V → ℚ) :
    validInput T q = true ↔
      T.DisjointSubtrees ∧ T.leaves = univ ∧ ∀ u v, q u v = q v u := by
  simp [validInput,distinctLeaves_iff,and_assoc]

/-- Select one defect set for all cuts and solve on the initial tree. -/
def solveGlobal (T : BinTree V) (q : V → V → ℚ) (k : ℕ) (r : V) : Option (List V) :=
  if validInput T q = true then
    match findDefect T.sides q k with
    | none => none
    | some D => some (rankSolve q r (GlobalPorts.pass fun _ => D) T)
  else none

theorem solveGlobal_isSome (T : BinTree V) (q : V → V → ℚ) (k : ℕ) (r : V) :
    (solveGlobal T q k r).isSome = true ↔
      T.DisjointSubtrees ∧ T.leaves = univ ∧ (∀ u v, q u v = q v u) ∧
      ∃ D : Finset V, D.card ≤ k ∧ IsDefect T.sides q D := by
  by_cases hv : validInput T q = true
  · rw [solveGlobal,if_pos hv]
    have hbase := (validInput_iff T q).mp hv
    cases hD : findDefect T.sides q k with
    | none =>
        simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
        rintro ⟨_,_,_,hex⟩
        have hs := (findDefect_success_iff T.sides q k).mpr hex
        simp [hD] at hs
    | some D =>
        simp only [Option.isSome_some,Bool.true_eq,true_iff]
        refine ⟨hbase.1,hbase.2.1,hbase.2.2,?_⟩
        exact (findDefect_success_iff T.sides q k).mp (by simp [hD])
  · rw [solveGlobal,if_neg hv]
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨hT,hu,hs,_⟩
    exact hv ((validInput_iff T q).mpr ⟨hT,hu,hs⟩)

theorem solveGlobal_sound {T : BinTree V} {q : V → V → ℚ} {k : ℕ} {r : V}
    {s : List V} (h : solveGlobal T q k r = some s) :
    let c := fun u v => (q u v : ℝ)
    IsTour r s ∧ ∀ l, IsTour r l → pathCost c r s r ≤ pathCost c r l r := by
  unfold solveGlobal at h
  split at h
  · rename_i hv
    split at h
    · contradiction
    · rename_i D hD
      obtain rfl := Option.some.inj h
      obtain ⟨hT,hu,hs⟩ := (validInput_iff T q).mp hv
      have hdef := (findDefect_sound hD).2
      exact GlobalPorts.rankSolve_global_exact T hT hu D q r hs hdef
  · contradiction

/-- A table of local defect sets. -/
def localTable (cuts : Finset (Finset V)) (q : V → V → ℚ) (k : ℕ) :
    List (Finset V × Option (Finset V)) :=
  (cuts.sort setLE).map fun C => (C,findDefect {C} q k)

omit [Fintype V] in
private theorem lookup_map (C : Finset V) (f : Finset V → Option (Finset V))
    (xs : List (Finset V)) :
    (List.lookup C (xs.map fun P => (P,f P))).join = if C ∈ xs then f C else none := by
  induction xs with
  | nil => simp
  | cons P xs ih =>
      by_cases h : C = P
      · subst P
        simp
      · rw [List.map_cons,List.lookup_cons,show (C == P) = false from beq_eq_false_iff_ne.mpr h]
        simpa only [Bool.false_eq_true, List.mem_cons,h,false_or] using ih

theorem lookup_localTable (cuts : Finset (Finset V)) (q : V → V → ℚ)
    (k : ℕ) (C : Finset V) :
    (List.lookup C (localTable cuts q k)).join =
      if C ∈ cuts then findDefect {C} q k else none := by
  rw [localTable,lookup_map]
  congr 1
  exact propext (Finset.mem_sort setLE)

/-- Each local search must succeed. -/
def localReady (rows : List (Finset V × Option (Finset V))) : Bool :=
  rows.all fun row => row.2.isSome

theorem localReady_iff (cuts : Finset (Finset V)) (q : V → V → ℚ) (k : ℕ) :
    localReady (localTable cuts q k) = true ↔
      ∀ C ∈ cuts, (findDefect {C} q k).isSome = true := by
  rw [localReady,List.all_eq_true]
  constructor
  · intro h C hC
    apply h (C,findDefect {C} q k)
    rw [localTable,List.mem_map]
    exact ⟨C,(Finset.mem_sort setLE).mpr hC,rfl⟩
  · intro h row hrow
    rw [localTable,List.mem_map] at hrow
    obtain ⟨C,hC,rfl⟩ := hrow
    exact h C ((Finset.mem_sort setLE).mp hC)

/-- If the table has no entry for a cut, use the empty set. -/
def localDirty (rows : List (Finset V × Option (Finset V))) (C : Finset V) : Finset V :=
  (List.lookup C rows).join.getD ∅

/-- Select one defect set for each cut and apply the local rank solver. -/
def solveLocal (T : BinTree V) (q : V → V → ℚ) (k : ℕ) (r : V) : Option (List V) :=
  if h : validInput T q = true then
    let rows := localTable T.sides q k
    if localReady rows then
      let hv := (validInput_iff T q).mp h
      some (rankOptimize T hv.1 hv.2.1 (localDirty rows) k q r)
    else none
  else none

theorem solveLocal_isSome (T : BinTree V) (q : V → V → ℚ) (k : ℕ) (r : V) :
    (solveLocal T q k r).isSome = true ↔
      T.DisjointSubtrees ∧ T.leaves = univ ∧ (∀ u v, q u v = q v u) ∧
      ∀ C ∈ T.sides, ∃ D : Finset V, D.card ≤ k ∧ IsDefect {C} q D := by
  by_cases hv : validInput T q = true
  · rw [solveLocal,dif_pos hv]
    have hbase := (validInput_iff T q).mp hv
    dsimp only
    by_cases hr : localReady (localTable T.sides q k) = true
    · simp only [hr]
      rw [if_pos True.intro]
      simp only [Option.isSome_some,Bool.true_eq]
      change True ↔ T.DisjointSubtrees ∧ T.leaves = univ ∧
        (∀ u v, q u v = q v u) ∧
        ∀ C ∈ T.sides, ∃ D : Finset V, D.card ≤ k ∧ IsDefect {C} q D
      constructor
      · intro _
        refine ⟨hbase.1,hbase.2.1,hbase.2.2,?_⟩
        have hall := (localReady_iff T.sides q k).mp hr
        intro C hC
        exact (findDefect_success_iff {C} q k).mp (hall C hC)
      · intro _
        trivial
    · simp only [hr]
      rw [if_neg (by decide : ¬ false = true)]
      simp only [Option.isSome_none,Bool.false_eq_true]
      change False ↔ T.DisjointSubtrees ∧ T.leaves = univ ∧
        (∀ u v, q u v = q v u) ∧
        ∀ C ∈ T.sides, ∃ D : Finset V, D.card ≤ k ∧ IsDefect {C} q D
      constructor
      · intro hfalse
        exact hfalse.elim
      · rintro ⟨_,_,_,hall⟩
        exact False.elim (hr ((localReady_iff T.sides q k).mpr fun C hC =>
          (findDefect_success_iff {C} q k).mpr (hall C hC)))
  · rw [solveLocal,dif_neg hv]
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨hT,hu,hs,_⟩
    exact hv ((validInput_iff T q).mpr ⟨hT,hu,hs⟩)

theorem solveLocal_sound {T : BinTree V} {q : V → V → ℚ} {k : ℕ} {r : V}
    {s : List V} (h : solveLocal T q k r = some s) :
    let c := fun u v => (q u v : ℝ)
    IsTour r s ∧ ∀ l, IsTour r l → pathCost c r s r ≤ pathCost c r l r := by
  unfold solveLocal at h
  split at h
  · rename_i hv
    dsimp only at h
    split at h
    · rename_i hr
      obtain rfl := Option.some.inj h
      obtain ⟨hT,hu,hs⟩ := (validInput_iff T q).mp hv
      let rows := localTable T.sides q k
      have hall := (localReady_iff T.sides q k).mp hr
      have hlookup (C : Finset V) (hC : C ∈ T.sides) :
          (List.lookup C rows).join = findDefect {C} q k := by
        rw [show rows = localTable T.sides q k from rfl, lookup_localTable,if_pos hC]
      have hk (C : Finset V) (hC : C ∈ T.sides) : (localDirty rows C).card ≤ k := by
        obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (hall C hC)
        have heq : localDirty rows C = D := by rw [localDirty,hlookup C hC,hD]; rfl
        rw [heq]
        exact (findDefect_sound hD).1
      apply rankOptimize_exact T hT hu (localDirty rows) hk q r hs
      intro C hC u v x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
      obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (hall C hC)
      have heq : localDirty rows C = D := by rw [localDirty,hlookup C hC,hD]; rfl
      rw [heq] at h₅ h₆ h₇ h₈
      exact (findDefect_sound hD).2 C (mem_singleton_self C)
        u v x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    · contradiction
  · contradiction

private def testTree : BinTree (Fin 2) := .node (.leaf 0) (.leaf 1)
private def zeroCost (_ _ : Fin 2) : ℚ := 0

#guard (solveGlobal testTree zeroCost 0 0).isSome
#guard (solveLocal testTree zeroCost 0 0).isSome

#print axioms solveGlobal_isSome
#print axioms solveGlobal_sound
#print axioms lookup_localTable
#print axioms solveLocal_isSome
#print axioms solveLocal_sound

end TourDecomposition.AutoSolve
