import SelectedCutTours
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.RankNullity

open scoped BigOperators Matrix
open TSPRealTours SelectedCutTours

namespace RankObstruction

variable {V : Type*}

/-- Squared Euclidean distance on the integer plane. -/
def gridSqDist (g : V → ℤ × ℤ) (u v : V) : ℝ :=
  ((g u).1 - (g v).1 : ℝ) ^ 2 + ((g u).2 - (g v).2 : ℝ) ^ 2

/-- A grid step has squared distance one. -/
def IsUnitStep (g : V → ℤ × ℤ) (u v : V) : Prop :=
  gridSqDist g u v = 1

/-- Real coordinates on the integer plane. -/
def gridCoord (g : V → ℤ × ℤ) (v : V) : Fin 2 → ℝ :=
  ![((g v).1 : ℝ), ((g v).2 : ℝ)]

/-- The Gram matrix of a planar configuration. -/
def gram2 (x : V → Fin 2 → ℝ) (u v : V) : ℝ :=
  ∑ k : Fin 2, x u k * x v k

/-- Endpoint potential for squared norms of two-dimensional coordinates. -/
def pot2 (x : V → Fin 2 → ℝ) (u : V) : ℝ :=
  ∑ k : Fin 2, (x u k) ^ 2

/-- The Gram matrix times negative two. -/
def negTwoGram (x : V → Fin 2 → ℝ) (u v : V) : ℝ :=
  -2 * gram2 x u v

/-- The same cost with diagonal zero. -/
def diagShiftedGram [DecidableEq V] (x : V → Fin 2 → ℝ) (u v : V) : ℝ :=
  if u = v then 0 else negTwoGram x u v

/-- A constant shift on the off-diagonal entries of the grid cost. -/
def shiftedGridDist [DecidableEq V] (g : V → ℤ × ℤ) (M : ℝ) (u v : V) : ℝ :=
  if u = v then 0 else gridSqDist g u v + M

/-! ### Part 1: Grid distance bounds and exact tour threshold -/

theorem gridSqDist_symm (g : V → ℤ × ℤ) (u v : V) :
    gridSqDist g u v = gridSqDist g v u := by
  unfold gridSqDist
  ring

theorem gridSqDist_eq_int (g : V → ℤ × ℤ) (u v : V) :
    gridSqDist g u v = (((g u).1 - (g v).1) ^ 2 + ((g u).2 - (g v).2) ^ 2 : ℤ) := by
  unfold gridSqDist
  push_cast
  rfl

/-- Unit steps match the four orthogonal lattice neighbors. -/
theorem isUnitStep_iff (g : V → ℤ × ℤ) (u v : V) :
    IsUnitStep g u v ↔
      (|(g u).1 - (g v).1| = 1 ∧ (g u).2 = (g v).2) ∨
      ((g u).1 = (g v).1 ∧ |(g u).2 - (g v).2| = 1) := by
  unfold IsUnitStep
  rw [gridSqDist_eq_int]
  have hcast :
      ((((g u).1 - (g v).1) ^ 2 + ((g u).2 - (g v).2) ^ 2 : ℤ) : ℝ) = (1 : ℝ) ↔
        ((g u).1 - (g v).1) ^ 2 + ((g u).2 - (g v).2) ^ 2 = (1 : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  set dx : ℤ := (g u).1 - (g v).1
  set dy : ℤ := (g u).2 - (g v).2
  have hdx0 : (g u).1 = (g v).1 ↔ dx = 0 := sub_eq_zero.symm
  have hdy0 : (g u).2 = (g v).2 ↔ dy = 0 := sub_eq_zero.symm
  rw [hdx0, hdy0]
  constructor
  · intro h
    have hdx_le : dx ^ 2 ≤ 1 := by nlinarith [sq_nonneg dy]
    have hdy_le : dy ^ 2 ≤ 1 := by nlinarith [sq_nonneg dx]
    have hdx_lo : -1 ≤ dx := by nlinarith
    have hdx_hi : dx ≤ 1 := by nlinarith
    have hdy_lo : -1 ≤ dy := by nlinarith
    have hdy_hi : dy ≤ 1 := by nlinarith
    have hdx_cases : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have hdy_cases : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases hdx_cases with hdx | hdx | hdx <;> rcases hdy_cases with hdy | hdy | hdy <;>
      simp [hdx, hdy] at h ⊢
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h2, ← sq_abs dx, h1]; norm_num
    · rw [h1, ← sq_abs dy, h2]; norm_num

/-- The squared distance between different grid points is one or more. -/
theorem one_le_gridSqDist {g : V → ℤ × ℤ} (hg : Function.Injective g)
    {u v : V} (huv : u ≠ v) :
    1 ≤ gridSqDist g u v := by
  rw [gridSqDist_eq_int]
  have hne : g u ≠ g v := fun h => huv (hg h)
  have hpos : (1 : ℤ) ≤ ((g u).1 - (g v).1) ^ 2 + ((g u).2 - (g v).2) ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have h1 : ((g u).1 - (g v).1) ^ 2 = 0 := by nlinarith [sq_nonneg ((g u).1 - (g v).1), sq_nonneg ((g u).2 - (g v).2)]
    have h2 : ((g u).2 - (g v).2) ^ 2 = 0 := by nlinarith [sq_nonneg ((g u).1 - (g v).1), sq_nonneg ((g u).2 - (g v).2)]
    have ha : (g u).1 = (g v).1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hb : (g u).2 = (g v).2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    exact hne (Prod.ext ha hb)
  exact_mod_cast hpos

/-- The squared distance between distinct nonadjacent grid points is two or more. -/
theorem two_le_gridSqDist_of_not_unitStep {g : V → ℤ × ℤ} (hg : Function.Injective g)
    {u v : V} (huv : u ≠ v) (hnu : ¬ IsUnitStep g u v) :
    2 ≤ gridSqDist g u v := by
  have h1 := one_le_gridSqDist hg huv
  rw [gridSqDist_eq_int] at h1 ⊢
  have hne1 : ((g u).1 - (g v).1) ^ 2 + ((g u).2 - (g v).2) ^ 2 ≠ (1 : ℤ) := by
    intro heq
    apply hnu
    unfold IsUnitStep
    rw [gridSqDist_eq_int, heq]
    norm_num
  have hge1 : (1 : ℤ) ≤ ((g u).1 - (g v).1) ^ 2 + ((g u).2 - (g v).2) ^ 2 := by
    exact_mod_cast h1
  have hge2 : (2 : ℤ) ≤ ((g u).1 - (g v).1) ^ 2 + ((g u).2 - (g v).2) ^ 2 := by omega
  exact_mod_cast hge2

theorem pathCost_eq_sum_arcs (c : V → V → ℝ) (a : V) (l : List V) (z : V) :
    pathCost c a l z = ((arcs a l z).map (fun e => c e.1 e.2)).sum := by
  induction l generalizing a with
  | nil => simp [pathCost, arcs]
  | cons b l ih => simp [pathCost, arcs_cons, ih]

theorem arcs_length (a : V) (l : List V) (z : V) :
    (arcs a l z).length = l.length + 1 := by
  induction l generalizing a with
  | nil => simp [arcs]
  | cons b l ih => simp [arcs_cons, ih]

theorem tour_length_eq_card [Fintype V] {r : V} {l : List V} (ht : IsTour r l) :
    l.length + 1 = Fintype.card V := by
  classical
  have hnd : (r :: l).Nodup := List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩
  have hfin : (r :: l).toFinset = Finset.univ := by
    ext v
    simp [ht.2.2 v]
  have hcard := List.toFinset_card_of_nodup hnd
  rw [hfin, Finset.card_univ] at hcard
  simpa using hcard.symm

private theorem arc_ne_of_nodup_path {a z : V} {l : List V}
    (hnd : l.Nodup) (ha : a ∉ l) (hz : z ∉ l) (hl : l ≠ [])
    {e : V × V} (he : e ∈ arcs a l z) : e.1 ≠ e.2 := by
  induction l generalizing a with
  | nil => exact (hl rfl).elim
  | cons b l ih =>
    rw [arcs_cons, List.mem_cons] at he
    rcases he with rfl | he
    · intro h
      dsimp at h
      exact ha (by simp [h])
    · cases l with
      | nil =>
        simp [arcs] at he
        rcases he with rfl
        intro h
        dsimp at h
        exact hz (by simp [h])
      | cons c l =>
        have hnd' := (List.nodup_cons.mp hnd).2
        have hb' := (List.nodup_cons.mp hnd).1
        have hz' : z ∉ c :: l := fun h => hz (List.mem_cons_of_mem b h)
        exact ih hnd' hb' hz' (List.cons_ne_nil c l) he

theorem arc_ne_of_tour [Fintype V] {r : V} {l : List V} (ht : IsTour r l)
    (hcard : 2 ≤ Fintype.card V) {e : V × V} (he : e ∈ arcs r l r) :
    e.1 ≠ e.2 := by
  have hl : l ≠ [] := by
    intro h
    have hlen := tour_length_eq_card ht
    rw [h] at hlen
    simp at hlen
    omega
  exact arc_ne_of_nodup_path ht.1 ht.2.1 ht.2.1 hl he

private theorem list_sum_ge_length {α : Type*} (xs : List α) (f : α → ℝ)
    (h1 : ∀ x ∈ xs, 1 ≤ f x) :
    (xs.length : ℝ) ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    have hx := h1 x (by simp)
    have hxs := ih (fun y hy => h1 y (List.mem_cons_of_mem x hy))
    linarith

private theorem list_sum_eq_length_iff {α : Type*} (xs : List α) (f : α → ℝ)
    (h1 : ∀ x ∈ xs, 1 ≤ f x) :
    (xs.map f).sum = (xs.length : ℝ) ↔ ∀ x ∈ xs, f x = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    have hx := h1 x (by simp)
    have hxs_le := list_sum_ge_length xs f (fun y hy => h1 y (List.mem_cons_of_mem x hy))
    constructor
    · intro heq
      have hfx : f x = 1 := by linarith
      have hsum : (xs.map f).sum = (xs.length : ℝ) := by linarith
      have hall := (ih (fun y hy => h1 y (List.mem_cons_of_mem x hy))).mp hsum
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hfx
      · exact hall y hy
    · intro hall
      have hfx := hall x (by simp)
      have hsum := (ih (fun y hy => h1 y (List.mem_cons_of_mem x hy))).mpr
        (fun y hy => hall y (List.mem_cons_of_mem x hy))
      linarith

private theorem list_sum_ge_length_add_one {α : Type*} (xs : List α) (f : α → ℝ)
    (h1 : ∀ x ∈ xs, 1 ≤ f x) {x₀ : α} (hx₀ : x₀ ∈ xs) (h2 : 2 ≤ f x₀) :
    (xs.length : ℝ) + 1 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx₀
  | cons x xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · have hxs := list_sum_ge_length xs f (fun y hy => h1 y (List.mem_cons_of_mem x₀ hy))
      linarith
    · have hx := h1 x (by simp)
      have hxs := ih (fun y hy => h1 y (List.mem_cons_of_mem x hy)) hmem
      linarith

/-- Each tour on the grid costs `|V|` or more. -/
theorem tour_cost_ge_card [Fintype V] {g : V → ℤ × ℤ} (hg : Function.Injective g)
    {r : V} {l : List V} (ht : IsTour r l) (hcard : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ≤ pathCost (gridSqDist g) r l r := by
  rw [pathCost_eq_sum_arcs]
  have hlen : ((arcs r l r).length : ℝ) = (Fintype.card V : ℝ) := by
    rw [arcs_length, tour_length_eq_card ht]
  rw [← hlen]
  exact list_sum_ge_length (arcs r l r) (fun e => gridSqDist g e.1 e.2)
    (fun e he => one_le_gridSqDist hg (arc_ne_of_tour ht hcard he))

/-- A tour costs `|V|` if and only if each arc is a unit step. -/
theorem tour_cost_eq_card_iff [Fintype V] {g : V → ℤ × ℤ} (hg : Function.Injective g)
    {r : V} {l : List V} (ht : IsTour r l) (hcard : 2 ≤ Fintype.card V) :
    pathCost (gridSqDist g) r l r = (Fintype.card V : ℝ) ↔
      ∀ e ∈ arcs r l r, IsUnitStep g e.1 e.2 := by
  rw [pathCost_eq_sum_arcs]
  have hlen : ((arcs r l r).length : ℝ) = (Fintype.card V : ℝ) := by
    rw [arcs_length, tour_length_eq_card ht]
  rw [← hlen]
  exact list_sum_eq_length_iff (arcs r l r) (fun e => gridSqDist g e.1 e.2)
    (fun e he => one_le_gridSqDist hg (arc_ne_of_tour ht hcard he))

/-- One non-unit arc adds one or more units to the minimum cost. -/
theorem tour_cost_ge_card_add_one_of_not_all_unit [Fintype V] {g : V → ℤ × ℤ}
    (hg : Function.Injective g) {r : V} {l : List V} (ht : IsTour r l)
    (hcard : 2 ≤ Fintype.card V)
    (hbad : ∃ e ∈ arcs r l r, ¬ IsUnitStep g e.1 e.2) :
    (Fintype.card V : ℝ) + 1 ≤ pathCost (gridSqDist g) r l r := by
  obtain ⟨e₀, he₀, hnu⟩ := hbad
  rw [pathCost_eq_sum_arcs]
  have hlen : ((arcs r l r).length : ℝ) = (Fintype.card V : ℝ) := by
    rw [arcs_length, tour_length_eq_card ht]
  rw [← hlen]
  exact list_sum_ge_length_add_one (arcs r l r) (fun e => gridSqDist g e.1 e.2)
    (fun e he => one_le_gridSqDist hg (arc_ne_of_tour ht hcard he))
    he₀ (two_le_gridSqDist_of_not_unitStep hg (arc_ne_of_tour ht hcard he₀) hnu)

/-! ### Part 2: Endpoint-shift and diagonal-shift rank-two Gram factorization -/

/-- Grid squared distance equals an endpoint potential shift of a rank-two Gram matrix. -/
theorem gridSqDist_eq_endpoint_shift (g : V → ℤ × ℤ) (u v : V) :
    gridSqDist g u v =
      pot2 (gridCoord g) u + pot2 (gridCoord g) v + negTwoGram (gridCoord g) u v := by
  unfold gridSqDist pot2 negTwoGram gram2 gridCoord
  simp [Fin.sum_univ_two]
  ring

private theorem list_sum_map_tour [Fintype V] {r : V} {l : List V} (ht : IsTour r l) (p : V → ℝ) :
    ((r :: l).map p).sum = ∑ v : V, p v := by
  classical
  have hnd : (r :: l).Nodup := List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩
  have hfin : (r :: l).toFinset = Finset.univ := by
    ext v
    simp [ht.2.2 v]
  rw [← hfin, List.sum_toFinset _ hnd]

/-- A vertex potential adds the same constant to each tour cost. -/
theorem pathCost_add_potential [Fintype V] (c : V → V → ℝ) (p : V → ℝ)
    {r : V} {l : List V} (ht : IsTour r l) :
    pathCost (fun u v => p u + p v + c u v) r l r =
      2 * (∑ v : V, p v) + pathCost c r l r := by
  have hsplit : ∀ (a z : V) (m : List V),
      pathCost (fun u v => p u + p v + c u v) a m z =
        ((arcs a m z).map (fun e => p e.1)).sum +
        ((arcs a m z).map (fun e => p e.2)).sum +
        pathCost c a m z := by
    intro a z m
    induction m generalizing a with
    | nil => simp [pathCost, arcs]
    | cons b m ih =>
      simp only [pathCost, arcs_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hsplit]
  have hfst : (arcs r l r).map (fun e => p e.1) = (r :: l).map p := by
    change ((arcs r l r).map (p ∘ Prod.fst)) = (r :: l).map p
    rw [← List.map_map]
    unfold arcs
    rw [List.map_fst_zip (by simp)]
  have hsnd : (arcs r l r).map (fun e => p e.2) = (l ++ [r]).map p := by
    change ((arcs r l r).map (p ∘ Prod.snd)) = (l ++ [r]).map p
    rw [← List.map_map]
    unfold arcs
    rw [List.map_snd_zip (by simp)]
  have hperm : ((l ++ [r]).map p).sum = ((r :: l).map p).sum := by
    have hp : (l ++ [r]).Perm (r :: l) := by
      change (l ++ [r]).Perm ([r] ++ l)
      exact List.perm_append_comm
    exact (hp.map p).sum_eq
  rw [hfst, hsnd, hperm, list_sum_map_tour ht p]
  ring

/-- On two or more vertices, diagonal entries do not change tour costs. -/
theorem pathCost_diag_invariant [Fintype V] (c₁ c₂ : V → V → ℝ)
    (hoff : ∀ u v, u ≠ v → c₁ u v = c₂ u v)
    {r : V} {l : List V} (ht : IsTour r l) (hcard : 2 ≤ Fintype.card V) :
    pathCost c₁ r l r = pathCost c₂ r l r := by
  rw [pathCost_eq_sum_arcs, pathCost_eq_sum_arcs]
  congr 1
  apply List.map_congr_left
  intro e he
  exact hoff e.1 e.2 (arc_ne_of_tour ht hcard he)

/-- For rank two, the threshold is exact if and only if all arcs are unit steps. -/
theorem negTwoGram_tour_threshold_iff [Fintype V] {g : V → ℤ × ℤ} (hg : Function.Injective g)
    {r : V} {l : List V} (ht : IsTour r l) (hcard : 2 ≤ Fintype.card V) :
    pathCost (negTwoGram (gridCoord g)) r l r =
      (Fintype.card V : ℝ) - 2 * (∑ v : V, pot2 (gridCoord g) v) ↔
      ∀ e ∈ arcs r l r, IsUnitStep g e.1 e.2 := by
  have hfun : gridSqDist g = fun u v =>
      pot2 (gridCoord g) u + pot2 (gridCoord g) v + negTwoGram (gridCoord g) u v := by
    funext u v
    exact gridSqDist_eq_endpoint_shift g u v
  have hshift : pathCost (gridSqDist g) r l r =
      2 * (∑ v : V, pot2 (gridCoord g) v) + pathCost (negTwoGram (gridCoord g)) r l r := by
    rw [hfun]
    exact pathCost_add_potential (negTwoGram (gridCoord g)) (pot2 (gridCoord g)) ht
  rw [← tour_cost_eq_card_iff hg ht hcard, hshift]
  constructor <;> intro h <;> linarith

/-- The zero-diagonal matrix diagShiftedGram gives the same tour cost as negTwoGram. -/
theorem diagShiftedGram_tour_eq [Fintype V] [DecidableEq V] (x : V → Fin 2 → ℝ)
    {r : V} {l : List V} (ht : IsTour r l) (hcard : 2 ≤ Fintype.card V) :
    pathCost (diagShiftedGram x) r l r = pathCost (negTwoGram x) r l r := by
  apply pathCost_diag_invariant _ _ _ ht hcard
  intro u v huv
  simp [diagShiftedGram, huv]

/-- Explicit matrix factorization of gram2 through two-dimensional coordinates. -/
theorem gram2_matrix_factor (x : V → Fin 2 → ℝ) :
    Matrix.of (gram2 x) = (Matrix.of x) * (Matrix.of x)ᵀ := by
  ext u v
  simp [gram2, Matrix.mul_apply, Matrix.transpose_apply]

private theorem finrank_range_mul_le {r : ℕ} [Fintype V]
    (A : Matrix V (Fin r) ℝ) (B : Matrix (Fin r) V ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (A * B))) ≤ r := by
  have hle : LinearMap.range (Matrix.mulVecLin (A * B)) ≤
      LinearMap.range (Matrix.mulVecLin A) := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range (Matrix.mulVecLin B) (Matrix.mulVecLin A)
  calc
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (A * B)))
        ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A)) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (Fin r → ℝ) := LinearMap.finrank_range_le (Matrix.mulVecLin A)
    _ = r := Module.finrank_fin_fun ℝ

/-- A planar Gram matrix has rank at most two. -/
theorem gram2_finrank_le_two [Fintype V] (x : V → Fin 2 → ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (Matrix.of (gram2 x)))) ≤ 2 := by
  rw [gram2_matrix_factor]
  exact finrank_range_mul_le (Matrix.of x) (Matrix.of x)ᵀ

/-- A scalar multiple of this Gram matrix has rank at most two. -/
theorem negTwoGram_finrank_le_two [Fintype V] (x : V → Fin 2 → ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (Matrix.of (negTwoGram x)))) ≤ 2 := by
  have hfac : Matrix.of (negTwoGram x) = ((-2 : ℝ) • Matrix.of x) * (Matrix.of x)ᵀ := by
    rw [Matrix.smul_mul, ← gram2_matrix_factor]
    ext u v
    simp [negTwoGram]
  rw [hfac]
  exact finrank_range_mul_le ((-2 : ℝ) • Matrix.of x) (Matrix.of x)ᵀ

/-- The Gram matrix is positive semidefinite. -/
theorem gram2_posSemidef [Fintype V] (x : V → Fin 2 → ℝ) :
    (Matrix.of (gram2 x)).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext u v
    simp [Matrix.conjTranspose_apply, gram2, mul_comm]
  · intro f
    have hquad : dotProduct (star f) ((Matrix.of (gram2 x)) *ᵥ f) =
        ∑ k : Fin 2, (∑ u : V, x u k * f u) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, gram2, star_trivial,
        Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
        Finset.sum_add_distrib, sq]
      congr 1 <;>
      · apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        ring
    rw [hquad]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)

/-- The squared-distance matrix has rank at most four before any shift. -/
theorem gridSqDist_finrank_le_four [Fintype V] (g : V → ℤ × ℤ) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (Matrix.of (gridSqDist g)))) ≤ 4 := by
  let x := gridCoord g
  let A : Matrix V (Fin 4) ℝ := Matrix.of (fun u => ![pot2 x u, 1, -2 * x u 0, -2 * x u 1])
  let B : Matrix (Fin 4) V ℝ := Matrix.of (fun k v => ![1, pot2 x v, x v 0, x v 1] k)
  have hfac : Matrix.of (gridSqDist g) = A * B := by
    ext u v
    rw [Matrix.of_apply, gridSqDist_eq_endpoint_shift]
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_four, x, negTwoGram, gram2, Fin.sum_univ_two]
    ring
  rw [hfac]
  exact finrank_range_mul_le A B

/-! ### Part 3: Metric and strict-inequality caveats -/

/-- The triangle inequality fails for the squared distances of three collinear points. -/
theorem gridSqDist_violates_triangle :
    gridSqDist id ((0 : ℤ), (0 : ℤ)) (1, 0) + gridSqDist id (1, 0) (2, 0) <
      gridSqDist id (0, 0) (2, 0) := by
  unfold gridSqDist
  norm_num

/-- The shift `M > D - 2` gives a strict triangle inequality on distinct triples. -/
theorem shiftedGridDist_strict_triangle [DecidableEq V] {g : V → ℤ × ℤ}
    (hg : Function.Injective g) {D M : ℝ}
    (hD : ∀ u v, gridSqDist g u v ≤ D) (hM : D - 2 < M)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    shiftedGridDist g M u w < shiftedGridDist g M u v + shiftedGridDist g M v w := by
  simp only [shiftedGridDist, if_neg huw, if_neg huv, if_neg hvw]
  have h1 := one_le_gridSqDist hg huv
  have h2 := one_le_gridSqDist hg hvw
  have h3 := hD u w
  linarith

/-- The shift `M > D - 2` with `M ≥ -1` gives the full triangle inequality. -/
theorem shiftedGridDist_triangle [DecidableEq V] {g : V → ℤ × ℤ}
    (hg : Function.Injective g) {D M : ℝ}
    (hD : ∀ u v, gridSqDist g u v ≤ D) (hM : D - 2 < M) (hM1 : -1 ≤ M)
    (u v w : V) :
    shiftedGridDist g M u w ≤ shiftedGridDist g M u v + shiftedGridDist g M v w := by
  by_cases huw : u = w
  · subst w
    simp only [shiftedGridDist, ↓reduceIte]
    by_cases huv : u = v
    · subst v; simp
    · simp only [if_neg huv, if_neg (Ne.symm huv)]
      have h1 := one_le_gridSqDist hg huv
      have h2 := one_le_gridSqDist hg (Ne.symm huv)
      linarith
  · by_cases huv : u = v
    · subst v; simp [shiftedGridDist]
    · by_cases hvw : v = w
      · subst w; simp [shiftedGridDist]
      · exact (shiftedGridDist_strict_triangle hg hD hM huv hvw huw).le

/-- The shifted costs use the same rank-two Gram matrix. -/
theorem shiftedGridDist_offdiag_endpoint_shift [DecidableEq V] (g : V → ℤ × ℤ) (M : ℝ)
    {u v : V} (huv : u ≠ v) :
    shiftedGridDist g M u v =
      (pot2 (gridCoord g) u + M / 2) + (pot2 (gridCoord g) v + M / 2) +
        negTwoGram (gridCoord g) u v := by
  simp only [shiftedGridDist, if_neg huv, gridSqDist_eq_endpoint_shift]
  ring

/-- The shifted metric has the same unit-step criterion. -/
theorem shiftedGridDist_tour_threshold_iff [Fintype V] [DecidableEq V] {g : V → ℤ × ℤ}
    (hg : Function.Injective g) (M : ℝ)
    {r : V} {l : List V} (ht : IsTour r l) (hcard : 2 ≤ Fintype.card V) :
    pathCost (shiftedGridDist g M) r l r = (Fintype.card V : ℝ) * (1 + M) ↔
      ∀ e ∈ arcs r l r, IsUnitStep g e.1 e.2 := by
  have hshift : pathCost (shiftedGridDist g M) r l r =
      pathCost (fun u v => (M / 2) + (M / 2) + gridSqDist g u v) r l r := by
    apply pathCost_diag_invariant _ _ _ ht hcard
    intro u v huv
    simp only [shiftedGridDist, if_neg huv]
    ring
  rw [hshift, pathCost_add_potential (gridSqDist g) (fun _ => M / 2) ht]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← tour_cost_eq_card_iff hg ht hcard]
  constructor <;> intro h <;> linarith

private theorem list_sum_abs_sub_lt {α : Type*} (xs : List α) (f₁ f₂ : α → ℝ) (ε : ℝ)
    (hxs : xs ≠ []) (hdiff : ∀ x ∈ xs, |f₁ x - f₂ x| < ε) :
    |(xs.map f₁).sum - (xs.map f₂).sum| < (xs.length : ℝ) * ε := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons x xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    have hx := hdiff x (by simp)
    cases xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero, List.length_nil, Nat.cast_zero, zero_add,
        one_mul]
      exact hx
    | cons y ys =>
      have htail := ih (List.cons_ne_nil y ys) (fun z hz => hdiff z (List.mem_cons_of_mem x hz))
      have htri : |(f₁ x + (List.map f₁ (y :: ys)).sum) - (f₂ x + (List.map f₂ (y :: ys)).sum)| ≤
          |f₁ x - f₂ x| + |(List.map f₁ (y :: ys)).sum - (List.map f₂ (y :: ys)).sum| := by
        have hrew : (f₁ x + (List.map f₁ (y :: ys)).sum) - (f₂ x + (List.map f₂ (y :: ys)).sum) =
            (f₁ x - f₂ x) + ((List.map f₁ (y :: ys)).sum - (List.map f₂ (y :: ys)).sum) := by ring
        rw [hrew]
        exact abs_add_le _ _
      linarith

/-- Errors less than `1 / (2|V|)` on each off-diagonal entry keep a gap between unit tours and other tours. -/
theorem perturbed_tour_separation [Fintype V] {g : V → ℤ × ℤ} (hg : Function.Injective g)
    (c' : V → V → ℝ) {r : V} {l : List V} (ht : IsTour r l) (hcard : 2 ≤ Fintype.card V)
    (hpert : ∀ u v, u ≠ v → |c' u v - gridSqDist g u v| < 1 / (2 * (Fintype.card V : ℝ))) :
    (∀ e ∈ arcs r l r, IsUnitStep g e.1 e.2) ↔
      pathCost c' r l r < (Fintype.card V : ℝ) + 1 / 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hne_arcs : arcs r l r ≠ [] := by
    intro h
    have hlen := arcs_length r l r
    rw [h] at hlen
    simp at hlen
  have hlen : ((arcs r l r).length : ℝ) = (Fintype.card V : ℝ) := by
    rw [arcs_length, tour_length_eq_card ht]
  have herr : |pathCost c' r l r - pathCost (gridSqDist g) r l r| < 1 / 2 := by
    rw [pathCost_eq_sum_arcs, pathCost_eq_sum_arcs]
    have h := list_sum_abs_sub_lt (arcs r l r)
      (fun e => c' e.1 e.2) (fun e => gridSqDist g e.1 e.2) (1 / (2 * (Fintype.card V : ℝ)))
      hne_arcs (fun e he => hpert e.1 e.2 (arc_ne_of_tour ht hcard he))
    rw [hlen] at h
    have hcancel : (Fintype.card V : ℝ) * (1 / (2 * (Fintype.card V : ℝ))) = 1 / 2 := by
      field_simp
      ring
    rwa [hcancel] at h
  have herr' := abs_lt.mp herr
  constructor
  · intro hall
    have heq := (tour_cost_eq_card_iff hg ht hcard).mpr hall
    linarith
  · intro hlt
    by_contra hnot
    have hbad : ∃ e ∈ arcs r l r, ¬ IsUnitStep g e.1 e.2 := by
      simpa [not_forall] using hnot
    have hge := tour_cost_ge_card_add_one_of_not_all_unit hg ht hcard hbad
    linarith

/-- Two parallel unit edges can have negative 2-opt gain at rank two. -/
theorem rankTwo_parallel_crossing_negative_gain :
    gridSqDist id ((0 : ℤ), (0 : ℤ)) (1, 0) + gridSqDist id (0, 2) (1, 2) <
      gridSqDist id (0, 0) (0, 2) + gridSqDist id (1, 0) (1, 2) := by
  unfold gridSqDist
  norm_num

/-! ### Part 4: Surviving result at rank one with dirty vertices or bad edges -/

/-- Exact 2-opt gain identity for an endpoint shift of a rank-one Gram matrix. -/
theorem rankOne_gain_eq (c : V → V → ℝ) (p z : V → ℝ) {a b x y : V}
    (hab : c a b = p a + p b - 2 * (z a * z b))
    (hxy : c x y = p x + p y - 2 * (z x * z y))
    (hax : c a x = p a + p x - 2 * (z a * z x))
    (hby : c b y = p b + p y - 2 * (z b * z y)) :
    c a b + c x y - (c a x + c b y) = 2 * (z y - z a) * (z b - z x) := by
  rw [hab, hxy, hax, hby]
  ring

/-- A tie at the threshold gives zero gain at rank one. -/
theorem rankOne_tie_zero_gain (c : V → V → ℝ) (p z : V → ℝ) {a b x y : V}
    (hab : c a b = p a + p b - 2 * (z a * z b))
    (hxy : c x y = p x + p y - 2 * (z x * z y))
    (hax : c a x = p a + p x - 2 * (z a * z x))
    (hby : c b y = p b + p y - 2 * (z b * z y))
    (htie : z a = z y) :
    c a x + c b y = c a b + c x y := by
  have h := rankOne_gain_eq c p z hab hxy hax hby
  rw [htie] at h
  linarith

/-- A strict threshold at rank one separates clean pairs in the presence of dirty vertices. -/
theorem rankOne_crossing_bound (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (p z : V → ℝ) (t : ℝ) (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (D : Finset V)
    (hclean : ∀ u v, u ∉ D → v ∉ D → u ≠ v → c u v = p u + p v - 2 * (z u * z v))
    (hcutL : ∀ v, v ∉ D → s v = false → z v ≤ t)
    (hcutR : ∀ v, v ∉ D → s v = true → t < z v)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    crossing s r l r ≤ 2 * D.card + 2 := by
  apply SelectedCutTours.crossing_bound c hs s r l ht D _ ho
  intro a b x y ha hx hb hy da db dx dy hax hby
  have hab : a ≠ b := by intro h; subst h; simp [ha] at hb
  have hxy : x ≠ y := by intro h; subst h; simp [hx] at hy
  have hg := rankOne_gain_eq c p z
    (hclean a b da db hab) (hclean x y dx dy hxy)
    (hclean a x da dx hax) (hclean b y db dy hby)
  have h1 : 0 < z y - z a := by linarith [hcutL a da ha, hcutR y dy hy]
  have h2 : 0 < z b - z x := by linarith [hcutL x dx hx, hcutR b db hb]
  have hpos : 0 < 2 * (z y - z a) * (z b - z x) := by positivity
  linarith

/-- Each strict rank-one threshold cut has at most two clean arcs in each optimal tour. -/
theorem rankOne_clean_crossings_le_two [DecidableEq V] (c : V → V → ℝ)
    (hs : ∀ i j, c i j = c j i) (p z : V → ℝ) (t : ℝ) (s : V → Bool)
    (r : V) (l : List V) (ht : IsTour r l) (D : Finset V)
    (hclean : ∀ u v, u ∉ D → v ∉ D → u ≠ v → c u v = p u + p v - 2 * (z u * z v))
    (hcutL : ∀ v, v ∉ D → s v = false → z v ≤ t)
    (hcutR : ∀ v, v ∉ D → s v = true → t < z v)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    ((arcs r l r).toFinset.filter
      (fun e => s e.1 ≠ s e.2 ∧ e.1 ∉ D ∧ e.2 ∉ D)).card ≤ 2 := by
  apply SelectedCutTours.clean_crossings_le_two c hs s r l ht D _ ho
  intro a b x y ha hx hb hy da db dx dy hax hby
  have hab : a ≠ b := by intro h; subst h; simp [ha] at hb
  have hxy : x ≠ y := by intro h; subst h; simp [hx] at hy
  have hg := rankOne_gain_eq c p z
    (hclean a b da db hab) (hclean x y dx dy hxy)
    (hclean a x da dx hax) (hclean b y db dy hby)
  have h1 : 0 < z y - z a := by linarith [hcutL a da ha, hcutR y dy hy]
  have h2 : 0 < z b - z x := by linarith [hcutL x dx hx, hcutR b db hb]
  have hpos : 0 < 2 * (z y - z a) * (z b - z x) := by positivity
  linarith

/-- At rank one, `|E|` edge exceptions give a bound of `2|E| + 2` crossings. -/
theorem rankOne_bad_edges_crossing_bound (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (p z : V → ℝ) (t : ℝ) (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (E : Finset (V × V))
    (hgood : ∀ u v, u ≠ v → (u, v) ∉ E → (v, u) ∉ E → c u v = p u + p v - 2 * (z u * z v))
    (hcutL : ∀ v, s v = false → z v ≤ t)
    (hcutR : ∀ v, s v = true → t < z v)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    crossing s r l r ≤ 2 * E.card + 2 := by
  apply SelectedCutTours.crossing_bound_of_bad_edges c hs s r l ht E _ ho
  intro a b x y ha hx hb hy hax hby hno
  have hab : a ≠ b := by intro h; subst h; simp [ha] at hb
  have hxy : x ≠ y := by intro h; subst h; simp [hx] at hy
  have notE : ∀ u v, u ∈ ({a, b, x, y} : Set V) → v ∈ ({a, b, x, y} : Set V) →
      (u, v) ∉ E ∧ (v, u) ∉ E := by
    intro u v hu hv
    exact ⟨fun h => hno u v h hu hv, fun h => hno v u h hv hu⟩
  have h1 := notE a b (by simp) (by simp)
  have h2 := notE x y (by simp) (by simp)
  have h3 := notE a x (by simp) (by simp)
  have h4 := notE b y (by simp) (by simp)
  have hg := rankOne_gain_eq c p z
    (hgood a b hab h1.1 h1.2) (hgood x y hxy h2.1 h2.2)
    (hgood a x hax h3.1 h3.2) (hgood b y hby h4.1 h4.2)
  have hp1 : 0 < z y - z a := by linarith [hcutL a ha, hcutR y hy]
  have hp2 : 0 < z b - z x := by linarith [hcutL x hx, hcutR b hb]
  have hpos : 0 < 2 * (z y - z a) * (z b - z x) := by positivity
  linarith

/-- With no exceptions, each optimal tour crosses a proper rank-one threshold cut two times. -/
theorem rankOne_exactly_two (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (p z : V → ℝ) (t : ℝ) (s : V → Bool) (r : V) (l : List V) (ht : IsTour r l)
    (hr : s r = false) (hn : ∃ v, s v = true)
    (hall : ∀ u v, u ≠ v → c u v = p u + p v - 2 * (z u * z v))
    (hcutL : ∀ v, s v = false → z v ≤ t)
    (hcutR : ∀ v, s v = true → t < z v)
    (ho : ∀ l', IsTour r l' → pathCost c r l r ≤ pathCost c r l' r) :
    crossing s r l r = 2 := by
  apply SelectedCutTours.exactly_two c hs s r l ht hr hn _ ho
  intro a b x y ha hx hb hy hax hby
  have hab : a ≠ b := by intro h; subst h; simp [ha] at hb
  have hxy : x ≠ y := by intro h; subst h; simp [hx] at hy
  have hg := rankOne_gain_eq c p z
    (hall a b hab) (hall x y hxy) (hall a x hax) (hall b y hby)
  have hp1 : 0 < z y - z a := by linarith [hcutL a ha, hcutR y hy]
  have hp2 : 0 < z b - z x := by linarith [hcutL x hx, hcutR b hb]
  have hpos : 0 < 2 * (z y - z a) * (z b - z x) := by positivity
  linarith

#print axioms isUnitStep_iff
#print axioms tour_cost_ge_card
#print axioms tour_cost_eq_card_iff
#print axioms tour_cost_ge_card_add_one_of_not_all_unit
#print axioms gridSqDist_eq_endpoint_shift
#print axioms pathCost_add_potential
#print axioms negTwoGram_tour_threshold_iff
#print axioms diagShiftedGram_tour_eq
#print axioms gram2_matrix_factor
#print axioms gram2_finrank_le_two
#print axioms negTwoGram_finrank_le_two
#print axioms gram2_posSemidef
#print axioms gridSqDist_finrank_le_four
#print axioms gridSqDist_violates_triangle
#print axioms shiftedGridDist_strict_triangle
#print axioms shiftedGridDist_triangle
#print axioms shiftedGridDist_offdiag_endpoint_shift
#print axioms shiftedGridDist_tour_threshold_iff
#print axioms perturbed_tour_separation
#print axioms rankTwo_parallel_crossing_negative_gain
#print axioms rankOne_gain_eq
#print axioms rankOne_tie_zero_gain
#print axioms rankOne_crossing_bound
#print axioms rankOne_clean_crossings_le_two
#print axioms rankOne_bad_edges_crossing_bound
#print axioms rankOne_exactly_two

end RankObstruction
