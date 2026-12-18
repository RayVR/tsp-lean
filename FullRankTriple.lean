import SixTripleSparse
import BoundaryShares
import FiveCityHull
import ShrinkTriples
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A full-rank boundary at a tight triple

Two three-city shores each carry one internal triple. Crossing triples use a
perturbed doubly stochastic table. The boundary matrix has full rank.
-/

namespace FractionalCuts.FullRankTriple

open Finset
open scoped Matrix

noncomputable section

abbrev City := Bool × Fin 3

def shore (b : Bool) : Finset City := univ.filter fun x => x.1 = b

def table (e : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 2 / 9 + e else 2 / 9 - e / 2

def third (i j : Fin 3) : Fin 3 := ![0, 2, 1] (i + j)

private theorem third_comm (i j : Fin 3) : third i j = third j i := by
  unfold third
  rw [add_comm]

def cross (e : ℝ) (a b c : City) : ℝ :=
  if a.1 ≠ b.1 ∧ b.1 = c.1 then
    if a.1 = false then table e a.2 (third b.2 c.2) / 3
    else table e (third b.2 c.2) a.2 / 3
  else 0

def tensor (e : ℝ) (a b c : City) : ℝ :=
  if a = b ∨ a = c ∨ b = c then 0
  else
    if a.1 = b.1 ∧ b.1 = c.1 then 1 / 3
    else cross e a b c + cross e b a c + cross e c a b

def boundary (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => used (tensor e) (false, i) (true, j)

private theorem shore_false : shore false = {(false, 0), (false, 1), (false, 2)} := by
  ext x
  rcases x with ⟨b, i⟩
  fin_cases b <;> fin_cases i <;> simp [shore]

private theorem shore_true : shore true = {(true, 0), (true, 1), (true, 2)} := by
  ext x
  rcases x with ⟨b, i⟩
  fin_cases b <;> fin_cases i <;> simp [shore]

private theorem cross_swap (e : ℝ) (a b c : City) : cross e a b c = cross e a c b := by
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  rcases c with ⟨c, k⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cross, third_comm]

private theorem tensor_perm (e : ℝ) (a b c : City) :
    tensor e a b c = tensor e b a c := by
  have hr : (a = b ∨ a = c ∨ b = c) ↔ (b = a ∨ b = c ∨ a = c) := by aesop
  have hs : (a.1 = b.1 ∧ b.1 = c.1) ↔ (b.1 = a.1 ∧ a.1 = c.1) := by aesop
  by_cases h : a = b ∨ a = c ∨ b = c
  · simp [tensor, h, hr.mp h]
  by_cases h' : a.1 = b.1 ∧ b.1 = c.1
  · simp only [tensor, if_neg h, if_neg (hr.not.mp h), if_pos h', if_pos (hs.mp h')]
  · simp only [tensor, if_neg h, if_neg (hr.not.mp h), if_neg h', if_neg (hs.not.mp h')]
    rw [cross_swap e c a b]
    ring

private theorem tensor_swap (e : ℝ) (a b c : City) :
    tensor e a b c = tensor e a c b := by
  have hr : (a = b ∨ a = c ∨ b = c) ↔ (a = c ∨ a = b ∨ c = b) := by aesop
  have hs : (a.1 = b.1 ∧ b.1 = c.1) ↔ (a.1 = c.1 ∧ c.1 = b.1) := by aesop
  by_cases h : a = b ∨ a = c ∨ b = c
  · simp [tensor, h, hr.mp h]
  by_cases h' : a.1 = b.1 ∧ b.1 = c.1
  · simp only [tensor, if_neg h, if_neg (hr.not.mp h), if_pos h', if_pos (hs.mp h')]
  · simp only [tensor, if_neg h, if_neg (hr.not.mp h), if_neg h', if_neg (hs.not.mp h')]
    rw [cross_swap e a b c]
    ring

private theorem table_row (e : ℝ) (i : Fin 3) : ∑ j, table e i j = 2 / 3 := by
  calc
    ∑ j, table e i j = ∑ j, ((2 / 9 - e / 2) + if i = j then 3 * e / 2 else 0) := by
      apply sum_congr rfl
      intro j _
      unfold table
      split_ifs <;> ring
    _ = 2 / 3 := by
      rw [sum_add_distrib, Fintype.sum_ite_eq]
      simp
      ring

private theorem table_column (e : ℝ) (j : Fin 3) : ∑ i, table e i j = 2 / 3 := by
  calc
    ∑ i, table e i j = ∑ i, table e j i := by
      apply sum_congr rfl
      intro i _
      simp [table, eq_comm]
    _ = 2 / 3 := table_row e j

private theorem table_bounds {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9) (i j : Fin 3) :
    0 ≤ table e i j ∧ table e i j ≤ 2 / 3 := by
  unfold table
  split_ifs <;> constructor <;> linarith

private theorem cross_nonneg {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9)
    (a b c : City) : 0 ≤ cross e a b c := by
  unfold cross table
  split_ifs <;> linarith

private theorem tensor_nonneg {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9) :
    ∀ a b c, 0 ≤ tensor e a b c := by
  intro a b c
  unfold tensor
  split_ifs <;> try norm_num
  exact add_nonneg (add_nonneg (cross_nonneg he0 he1 _ _ _) (cross_nonneg he0 he1 _ _ _))
    (cross_nonneg he0 he1 _ _ _)

private theorem tensor_diag (e : ℝ) (a b : City) : tensor e a b b = 0 := by
  simp [tensor]

private theorem used_false_false (e : ℝ) (i j : Fin 3) :
    used (tensor e) (false, i) (false, j) = if i = j then 0 else 5 / 9 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [used, tensor, cross, third, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_succ, table, Fin.mk.injEq, Fin.add_def] <;>
      simp at * <;> ring

private theorem used_true_true (e : ℝ) (i j : Fin 3) :
    used (tensor e) (true, i) (true, j) = if i = j then 0 else 5 / 9 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [used, tensor, cross, third, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_succ, table, Fin.mk.injEq, Fin.add_def] <;>
      simp at * <;> ring

private theorem used_false_true (e : ℝ) (i j : Fin 3) :
    used (tensor e) (false, i) (true, j) = 4 / 9 - 2 / 3 * table e i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [used, tensor, cross, third, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_succ, table, Fin.mk.injEq, Fin.add_def] <;>
      simp at * <;> ring

private theorem used_true_false (e : ℝ) (i j : Fin 3) :
    used (tensor e) (true, i) (false, j) = 4 / 9 - 2 / 3 * table e i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [used, tensor, cross, third, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_succ, table, Fin.mk.injEq, Fin.add_def] <;>
      simp at * <;> ring

private theorem used_formula (e : ℝ) (a b : City) :
    used (tensor e) a b =
      if a = b then 0
      else if a.1 = b.1 then 5 / 9
      else 4 / 9 - 2 / 3 * table e a.2 b.2 := by
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  cases a <;> cases b
  · simpa [Prod.ext_iff] using used_false_false e i j
  · simpa using used_false_true e i j
  · simpa using used_true_false e i j
  · simpa [Prod.ext_iff] using used_true_true e i j

private theorem tensor_degree (e : ℝ) (a : City) : ∑ b, used (tensor e) a b = 2 := by
  rcases a with ⟨a, i⟩
  cases a <;> fin_cases i <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ,
      used_formula, table, Fin.mk.injEq, Fin.add_def] <;> simp at * <;> ring

private theorem tensor_le_third {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9) :
    ∀ a b c, tensor e a b c ≤ 1 / 3 := by
  rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [tensor, cross,
    Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
    if_false, and_true, true_and, if_true]
  all_goals split_ifs <;> try norm_num
  all_goals
    have := table_bounds he0 he1 i (third j k)
    have := table_bounds he0 he1 j (third i k)
    have := table_bounds he0 he1 k (third i j)
    have := table_bounds he0 he1 (third j k) i
    have := table_bounds he0 he1 (third i k) j
    have := table_bounds he0 he1 (third i j) k
    linarith

private theorem used_le_two_thirds {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9)
    (a b : City) : used (tensor e) a b ≤ 2 / 3 := by
  rw [used_formula]
  split_ifs
  · norm_num
  · norm_num
  · linarith [(table_bounds he0 he1 a.2 b.2).1]

theorem tensor_weights {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9) :
    TripleWeights (tensor e) := by
  refine ⟨tensor_nonneg he0 he1, tensor_swap e, tensor_perm e, tensor_diag e,
    tensor_degree e, ?_⟩
  exact sparse_of_six (by simp [City]) (tensor_swap e) (tensor_perm e) (tensor_diag e)
    (tensor_degree e) (tensor_le_third he0 he1) (used_le_two_thirds he0 he1)

private theorem tensor_same_shore (e : ℝ) (b : Bool) (i j k : Fin 3) :
    tensor e (b, i) (b, j) (b, k) = if i = j ∨ i = k ∨ j = k then 0 else 1 / 3 := by
  simp [tensor, cross, Prod.ext_iff]

theorem tight_shore (e : ℝ) : tripleMass (tensor e) (shore false) = 2 := by
  rw [shore_false]
  unfold tripleMass
  norm_num [tensor_same_shore, Fin.ext_iff]

theorem boundary_formula (e : ℝ) (i j : Fin 3) :
    boundary e i j = if i = j then 8 / 27 - 2 * e / 3 else 8 / 27 + e / 3 := by
  rw [boundary, used_false_true]
  unfold table
  split_ifs <;> ring

theorem boundary_column_sum (e : ℝ) (j : Fin 3) : ∑ i, boundary e i j = 8 / 9 := by
  unfold boundary
  simp_rw [used_false_true]
  rw [sum_sub_distrib, sum_const]
  have hmul : (∑ x, 2 / 3 * table e x j) = 2 / 3 * ∑ x, table e x j := by
    rw [mul_sum]
  rw [hmul, table_column]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem boundary_det (e : ℝ) : Matrix.det (boundary e) = 8 / 9 * e ^ 2 := by
  rw [Matrix.det_fin_three]
  simp_rw [boundary_formula]
  norm_num [Fin.ext_iff]
  ring

theorem boundary_full_rank {e : ℝ} (he : e ≠ 0) : Matrix.det (boundary e) ≠ 0 := by
  rw [boundary_det]
  positivity

theorem boundary_quarter {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 9) (i j : Fin 3) :
    0 < boundary e i j ∧ (1 / 4) * (∑ k, boundary e k j) ≤ boundary e i j := by
  rw [boundary_column_sum, boundary_formula]
  split_ifs <;> constructor <;> linarith

theorem boundary_cap {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9) (i j : Fin 3) :
    0 ≤ boundary e i j ∧ boundary e i j ≤ (1 / 2) * (∑ k, boundary e k j) := by
  rw [boundary_column_sum, boundary_formula]
  split_ifs <;> constructor <;> linarith

theorem boundary_two_columns {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9)
    (i j k : Fin 3) (hjk : j ≠ k) :
    (1 / 2) * (∑ x, boundary e x j) ≤ boundary e i j + boundary e i k := by
  rw [boundary_column_sum, boundary_formula, boundary_formula]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [Fin.ext_iff] at hjk ⊢ <;>
    linarith

theorem boundary_endpoint (i j : Fin 3) :
    boundary (4 / 9) i j = if i = j then 0 else 4 / 9 := by
  rw [boundary_formula]
  split_ifs <;> ring

theorem quarter_rank_family {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 9) :
    TripleWeights (tensor e) ∧
      tripleMass (tensor e) (shore false) = 2 ∧
      Matrix.det (boundary e) ≠ 0 ∧
      ∀ i j, 0 < boundary e i j ∧
        (1 / 4) * (∑ k, boundary e k j) ≤ boundary e i j := by
  have he4 : e ≤ 4 / 9 := by linarith
  exact ⟨tensor_weights he0.le he4, tight_shore e, boundary_full_rank he0.ne',
    boundary_quarter he0.le he1⟩

theorem full_rank_family {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 4 / 9) :
    TripleWeights (tensor e) ∧
      tripleMass (tensor e) (shore false) = 2 ∧
      Matrix.det (boundary e) ≠ 0 ∧
      (∀ i j, 0 ≤ boundary e i j ∧
        boundary e i j ≤ (1 / 2) * (∑ k, boundary e k j)) ∧
      ∀ i j k, j ≠ k →
        (1 / 2) * (∑ x, boundary e x j) ≤ boundary e i j + boundary e i k := by
  exact ⟨tensor_weights he0.le he1, tight_shore e, boundary_full_rank he0.ne',
    boundary_cap he0.le he1, boundary_two_columns he0.le he1⟩

/-- Each matrix in this family has a tour mixture, even with a zero boundary diagonal. -/
theorem family_tour_hull (r : City) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 4 / 9) :
    used (tensor e) ∈ convexHull ℝ (TourHull.points r) := by
  let S := shore false
  let y := used (tensor e)
  have hu := tensor_weights he0 he1
  have hs : S.card = 3 := by simp [S,shore_false]
  have hc : Sᶜ.card = 3 := by rw [card_compl,hs]; simp [City]
  have ht : tripleMass (tensor e) S = 2 * ((S.card : ℝ) - 2) := by
    rw [tight_shore,hs]
    norm_num
  obtain ⟨T,hT,_,_,he,hhalf,_⟩ :=
    shrink_tight_triples hu S hs.ge (by omega) ht
  have hn : Fintype.card (Fin 2 ⊕ {v // v ∉ S}) = 5 := by rw [card_two_markers,hc]
  have hi (a : City) (ha : a ∈ S) : ∃ i, a = (false,i) :=
    ⟨a.2,Prod.ext (mem_filter.mp ha).2 rfl⟩
  have ho (b : City) (hb : b ∉ S) : ∃ j, b = (true,j) := by
    rcases b with ⟨_ | _,j⟩
    · exact (hb (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim
    exact ⟨j,rfl⟩
  have hcol (j : Fin 3) : (∑ a ∈ S, y a (true,j)) = 8 / 9 := by
    rw [← boundary_column_sum e j,Fin.sum_univ_three]
    simp [S,shore_false,y,boundary,add_assoc]
  refine hull_of_boundary_pairs r S hs (by omega) hu.feasible
    (hT.five_city_tour_hull hn (.inl 0)) he ?_ ?_ ?_
  · intro b
    rw [hhalf,hhalf]
    ring
  · intro a ha b hb
    obtain ⟨i,rfl⟩ := hi _ ha
    obtain ⟨j,rfl⟩ := ho _ hb
    have hh := (boundary_cap he0 he1 i j).2
    rw [boundary_column_sum] at hh
    change 2 * boundary e i j ≤ ∑ a ∈ S, y a (true,j)
    rw [hcol]
    linarith
  intro a ha b hb c hd hne _ _
  obtain ⟨i,rfl⟩ := hi _ ha
  obtain ⟨j,rfl⟩ := ho _ hb
  obtain ⟨k,rfl⟩ := ho _ hd
  have hh := boundary_two_columns he0 he1 i j k (fun h => hne (by rw [h]))
  rw [boundary_column_sum] at hh
  change 1 / 2 ≤ boundary e i j / (∑ a ∈ S, y a (true,j)) +
    boundary e i k / (∑ a ∈ S, y a (true,k))
  rw [hcol,hcol]
  linarith

#print axioms family_tour_hull
#print axioms tensor_weights
#print axioms boundary_det
#print axioms quarter_rank_family
#print axioms full_rank_family

end

end FractionalCuts.FullRankTriple
