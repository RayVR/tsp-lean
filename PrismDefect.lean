import OddDefect
import PrismSigned

/-!
Odd-parity deficiency bound on a two-layer prism from signed tests.
-/

namespace PrismDefect

open LiteralLifting LiftedSubtour PrismSigned

section Definitions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Vertical arc at index `u` from layer `b` to layer `!b`. -/
def vertArc (b : Bool) (u : I) : P I × P I :=
  ((u, b), (u, !b))

/-- Horizontal arc on layer `b` from `u` to `v`. -/
def horizArc (b : Bool) (u v : I) : P I × P I :=
  ((u, b), (v, b))

/-- Diagonal arc from `(u, b)` to `(j, !b)`. -/
def diagArc (b : Bool) (u j : I) : P I × P I :=
  ((u, b), (j, !b))

/-- Budget condition for arc set `S` at depth `k`. -/
def ok (d : ℕ) (S : Finset (P I × P I)) (k : ℕ) : Prop :=
  S.card + 2 * k ≤ 2 * d

/-- Child arc set with vertical `u` and horizontal `(u, v)`. -/
def child (b : Bool) (S : Finset (P I × P I)) (u v : I) : Finset (P I × P I) :=
  insert (horizArc b u v) (insert (vertArc b u) S)

/-- Vertical gap at index `u` on layer `b` for arc set `S`. -/
def vertGap (m : Finset (P I × P I) → ℝ) (b : Bool) (S : Finset (P I × P I)) (u : I) : ℝ :=
  m S - m (insert (vertArc b u) S)

/-- Sum of diagonal arc weights at `(u, b)` for arc set `S`. -/
def diag (m : Finset (P I × P I) → ℝ) (b : Bool) (S : Finset (P I × P I)) (u : I) : ℝ :=
  ∑ j ∈ Finset.univ.erase u, m (insert (diagArc b u j) S)

/-- Horizontal arc weight from `u` to `v` on layer `b` for arc set `S`. -/
def horiz (m : Finset (P I × P I) → ℝ) (b : Bool) (S : Finset (P I × P I)) (u v : I) : ℝ :=
  m (insert (horizArc b u v) S)

end Definitions

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem sum_prism_layers (f : P I → ℝ) (b : Bool) :
    ∑ v : P I, f v = (∑ j : I, f (j, b)) + ∑ j : I, f (j, !b) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

private theorem row_sum_eq
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ 2 * d) (u : I) :
    ∑ v : I, horiz m b S u v = m S + vertGap m b S u - diag m b S u := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simp [hS])
  have hrow : ∑ w : P I, m (insert ((u, b), w) S) = 2 * m S := hF.row_sum (u, b)
  rw [sum_prism_layers (fun w => m (insert ((u, b), w) S)) b] at hrow
  have hother :
      m (insert (vertArc b u) S) + diag m b S u =
        ∑ j : I, m (insert ((u, b), (j, !b)) S) :=
    Finset.add_sum_erase Finset.univ (fun j => m (insert ((u, b), (j, !b)) S))
      (Finset.mem_univ u)
  rw [← hother] at hrow
  have h1 :
      ∑ v : I, horiz m b S u v =
        2 * m S - (m (insert (vertArc b u) S) + diag m b S u) :=
    eq_sub_of_add_eq hrow
  rw [h1, two_mul, vertGap, ← sub_sub, add_sub_assoc]

private theorem insert_vert_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ 2 * d) (u : I) (e : P I × P I) :
    m (insert e (insert (vertArc b u) S)) ≤ m (insert e S) := by
  have hcard : (insert e S).card + ([] : List (P I × P I)).length ≤ 2 * d := by
    have hle := Finset.card_insert_le e S
    simp only [List.length_nil, add_zero]
    omega
  have hF : feasible (m (insert e S)) (fun p q => m (insert (p, q) (insert e S))) :=
    hfeas (insert e S) [] hcard
  rw [Finset.insert_comm]
  exact hF.le_q (u, b) (u, !b)

private theorem sum_child_eval_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} {N : List (P I × P I)}
    (hbudget : S.card + N.length + 1 ≤ 2 * d) (u : I) (A : Finset I) :
    ∑ v ∈ A, eval m (child b S u v) N ≤ eval m S N := by
  set S' : Finset (P I × P I) := insert (vertArc b u) S
  have hcard' : S'.card + N.length ≤ 2 * d := by
    have hle : S'.card ≤ S.card + 1 := Finset.card_insert_le (vertArc b u) S
    omega
  have hF' := hfeas S' N hcard'
  have hF := hfeas S N (by omega)
  have hrow :
      (∑ v : I, eval m (insert ((u, b), (v, b)) S') N) +
        ∑ j : I, eval m (insert ((u, b), (j, !b)) S') N =
      2 * eval m S' N := by
    rw [← sum_prism_layers (fun w => eval m (insert ((u, b), w) S') N) b]
    exact hF'.row_sum (u, b)
  have hfix : insert ((u, b), (u, !b)) S' = S' :=
    Finset.insert_eq_of_mem (Finset.mem_insert_self (vertArc b u) S)
  have hother :
      eval m S' N ≤ ∑ j : I, eval m (insert ((u, b), (j, !b)) S') N := by
    have hsplit :=
      Finset.add_sum_erase Finset.univ
        (fun j => eval m (insert ((u, b), (j, !b)) S') N) (Finset.mem_univ u)
    dsimp only at hsplit
    rw [← hsplit, hfix]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => hF'.nonneg_x (u, b) (j, !b))
  have hsum_all :
      ∑ v : I, eval m (insert ((u, b), (v, b)) S') N ≤ eval m S' N := by
    have hle :
        (∑ v : I, eval m (insert ((u, b), (v, b)) S') N) + eval m S' N ≤
          eval m S' N + eval m S' N := by
      rw [← two_mul, ← hrow]
      exact add_le_add_left hother _
    exact le_of_add_le_add_right hle
  have hsub :
      ∑ v ∈ A, eval m (child b S u v) N ≤
        ∑ v : I, eval m (insert ((u, b), (v, b)) S') N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hF'.nonneg_x (u, b) (v, b)
  have hmono : eval m S' N ≤ eval m S N := hF.le_q (u, b) (u, !b)
  exact le_trans hsub (le_trans hsum_all hmono)

private theorem sum_child_pos_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 2 ≤ 2 * d)
    (u : I) (A : Finset I) (e : P I × P I) :
    ∑ v ∈ A, m (insert e (child b S u v)) ≤ m (insert e S) := by
  have hbudget : (insert e S).card + ([] : List (P I × P I)).length + 1 ≤ 2 * d := by
    have hle := Finset.card_insert_le e S
    simp only [List.length_nil, add_zero]
    omega
  have hmain := sum_child_eval_le m d b hfeas hbudget u A
  have hcongr :
      ∑ v ∈ A, m (insert e (child b S u v)) =
        ∑ v ∈ A, eval m (child b (insert e S) u v) [] := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [eval, child]
    rw [Finset.insert_comm e (horizArc b u v), Finset.insert_comm e (vertArc b u)]
  rw [hcongr]
  simpa [eval] using hmain

private theorem sum_child_neg_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 2 ≤ 2 * d)
    (u : I) (A : Finset I) (e : P I × P I) :
    ∑ v ∈ A, (m (child b S u v) - m (insert e (child b S u v))) ≤
      m S - m (insert e S) := by
  have hbudget : S.card + ([e] : List (P I × P I)).length + 1 ≤ 2 * d := by
    simp only [List.length_singleton]
    omega
  simpa [eval] using sum_child_eval_le m d b hfeas hbudget u A

end Helpers

section Main

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Signed prism feasibility obeys `OddDefect.Hypotheses`. -/
theorem hypotheses
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    OddDefect.Hypotheses m (vertGap m b) (diag m b) (horiz m b) (child b) (ok d) where
  nonneg_mass := fun S k hok =>
    (hfeas S [] (by unfold ok at hok; simp only [List.length_nil, add_zero]; omega)).nonneg_q
  nonneg_vertGap := fun S k hok u => by
    have hF := hfeas S [] (by unfold ok at hok; simp only [List.length_nil, add_zero]; omega)
    exact sub_nonneg.mpr (hF.le_q (u, b) (u, !b))
  nonneg_diag := fun S k hok u => by
    have hF := hfeas S [] (by unfold ok at hok; simp only [List.length_nil, add_zero]; omega)
    exact Finset.sum_nonneg fun j _ => hF.nonneg_x (u, b) (j, !b)
  nonneg_horiz := fun S k hok u v =>
    (hfeas S [] (by unfold ok at hok; simp only [List.length_nil, add_zero]; omega)).nonneg_x
      (u, b) (v, b)
  horiz_symm := fun S k hok u v =>
    (hfeas S [] (by unfold ok at hok; simp only [List.length_nil, add_zero]; omega)).symm
      (u, b) (v, b)
  horiz_diag := fun S k hok u =>
    (hfeas S [] (by unfold ok at hok; simp only [List.length_nil, add_zero]; omega)).diag (u, b)
  row_sum := fun S k hok u =>
    row_sum_eq m d b hfeas (by unfold ok at hok; omega) u
  child_ok := fun S k hok u v _ => by
    unfold ok at hok ⊢
    have h1 := Finset.card_insert_le (horizArc b u v) (insert (vertArc b u) S)
    have h2 := Finset.card_insert_le (vertArc b u) S
    dsimp only [child]
    omega
  child_vertGap := fun S _ _ u v _ => by
    have hmem : vertArc b u ∈ child b S u v :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self (vertArc b u) S)
    rw [vertGap, Finset.insert_eq_of_mem hmem, sub_self]
  child_horiz := fun S _ _ u v _ => by
    have hmem : horizArc b u v ∈ child b S u v :=
      Finset.mem_insert_self (horizArc b u v) (insert (vertArc b u) S)
    rw [horiz, Finset.insert_eq_of_mem hmem]
  mass_le_split := fun S k hok R u hu => by
    have hS1 : S.card + 1 ≤ 2 * d := by
      unfold ok at hok
      omega
    set S' : Finset (P I × P I) := insert (vertArc b u) S
    have hS' : S'.card ≤ 2 * d := by
      have hle : S'.card ≤ S.card + 1 := Finset.card_insert_le (vertArc b u) S
      omega
    have hF' := hfeas S' [] (by simp only [List.length_nil, add_zero]; exact hS')
    have hrow' := row_sum_eq m d b hfeas hS' u
    have hvg' : vertGap m b S' u = 0 := by
      rw [vertGap, Finset.insert_eq_of_mem (Finset.mem_insert_self (vertArc b u) S), sub_self]
    rw [hvg', add_zero] at hrow'
    have hmass' : m S' = diag m b S' u + ∑ v : I, horiz m b S' u v := by
      rw [hrow', add_sub_cancel]
    have hpart :
        ∑ v : I, horiz m b S' u v =
          (∑ v ∈ Rᶜ, horiz m b S' u v) + ∑ v ∈ R.erase u, m (child b S u v) := by
      have hcompl := Finset.sum_add_sum_compl R (fun v => horiz m b S' u v)
      have herase := Finset.add_sum_erase R (fun v => horiz m b S' u v) hu
      dsimp only at herase
      have hdiag0 : horiz m b S' u u = 0 := hF'.diag (u, b)
      rw [hdiag0, zero_add] at herase
      rw [← hcompl, ← herase, add_comm]
      rfl
    have hdiag_le : diag m b S' u ≤ diag m b S u :=
      Finset.sum_le_sum fun j _ => insert_vert_le m d b hfeas hS1 u (diagArc b u j)
    have hcompl_le : ∑ v ∈ Rᶜ, horiz m b S' u v ≤ ∑ v ∈ Rᶜ, horiz m b S u v :=
      Finset.sum_le_sum fun v _ => insert_vert_le m d b hfeas hS1 u (horizArc b u v)
    have hmass_eq : m S = vertGap m b S u + m S' := by
      rw [vertGap, sub_add_cancel]
    rw [hmass_eq, hmass', hpart, OddDefect.loss]
    have hsum_le :
        diag m b S' u + ∑ v ∈ Rᶜ, horiz m b S' u v ≤
          diag m b S u + ∑ v ∈ Rᶜ, horiz m b S u v :=
      add_le_add hdiag_le hcompl_le
    rw [← add_assoc (diag m b S' u), ← add_assoc (vertGap m b S u),
      add_assoc (vertGap m b S u) (diag m b S u)]
    exact add_le_add_right (add_le_add_left hsum_le (vertGap m b S u)) _
  loss_sum_le := fun S k hok R u _ i _ => by
    have hS2 : S.card + 2 ≤ 2 * d := by
      unfold ok at hok
      omega
    have hv :
        ∑ v ∈ R.erase u, vertGap m b (child b S u v) i ≤ vertGap m b S i :=
      sum_child_neg_le m d b hfeas hS2 u (R.erase u) (vertArc b i)
    have hd :
        ∑ v ∈ R.erase u, diag m b (child b S u v) i ≤ diag m b S i := by
      unfold diag
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        sum_child_pos_le m d b hfeas hS2 u (R.erase u) (diagArc b i j)
    have hh :
        ∑ v ∈ R.erase u, ∑ w ∈ Rᶜ, horiz m b (child b S u v) i w ≤
          ∑ w ∈ Rᶜ, horiz m b S i w := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun w _ =>
        sum_child_pos_le m d b hfeas hS2 u (R.erase u) (horizArc b i w)
    simp only [OddDefect.loss, Finset.sum_add_distrib]
    exact add_le_add (add_le_add hv hd) hh

/-- On an odd prism, the layer `b` deficiency sum is `1` or more. -/
theorem defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤
      ∑ i : I,
        (1 - m {((i, b), (i, !b))} + ∑ j ∈ Finset.univ.erase i, m {((i, b), (j, !b))}) := by
  have hok0 : ok d (∅ : Finset (P I × P I)) d := by
    simp [ok]
  have hmain := OddDefect.mass_le_sum_univ (hypotheses m d b hfeas) d ∅ hok0 hcard
  simpa [hm0, vertGap, diag, vertArc, diagArc] using hmain

#print axioms hypotheses
#print axioms defect_ge_one

end Main

end PrismDefect
