import SquareFaces

/-!
The standard Sherali–Adams system uses one variable for each unordered edge.
-/

namespace StandardSA

open Finset LiteralLifting LiftedSubtour

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A canonical unordered edge. -/
abbrev Edge (V : Type*) [LinearOrder V] := {e : V × V // e.1 < e.2}

/-- The ordered representative of a canonical edge. -/
def ordered (e : Edge V) : V × V := e.1

omit [Fintype V] in
theorem ordered_injective : Function.Injective (ordered : Edge V → V × V) := by
  intro e f h
  exact Subtype.ext h

/-- Restrict ordered moments to canonical edges through degree `t+1`. -/
def ofOrdered (t : ℕ) (m : Finset (V × V) → ℝ) (S : Finset (Edge V)) : ℝ :=
  if S.card ≤ t+1 then m (S.image ordered) else 0

/-- The lifted value of the unordered edge between two vertices. -/
def value (y : Finset (Edge V) → ℝ) (S : Finset (Edge V))
    (N : List (Edge V)) (i j : V) : ℝ :=
  if hij : i < j then eval y (insert ⟨(i,j),hij⟩ S) N
  else if hji : j < i then eval y (insert ⟨(j,i),hji⟩ S) N
  else 0

/-- The standard level-`t` Sherali–Adams system for symmetric TSP. -/
structure Feasible (t : ℕ) (y : Finset (Edge V) → ℝ) : Prop where
  normalized : y ∅ = 1
  truncated : ∀ S, t+1 < S.card → y S = 0
  test_nonneg : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → 0 ≤ eval y S N
  box_nonneg : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ e, 0 ≤ eval y (insert e S) N
  box_le : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ e,
      eval y (insert e S) N ≤ eval y S N
  degree : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ i,
      ∑ j : V, value y S N i j = 2 * eval y S N
  subtour : ∀ S N, S ∩ N.toFinset = ∅ → N.Nodup →
    S.card + N.length ≤ t → ∀ f : V → Bool,
      (∃ a b, f a ≠ f b) →
      2 * eval y S N ≤
        (1 / 2 : ℝ) * ∑ i : V,
          ∑ j ∈ univ.filter (fun j => f i ≠ f j), value y S N i j

private def pull (m : Finset (V × V) → ℝ) (S : Finset (Edge V)) : ℝ :=
  m (S.image ordered)

omit [Fintype V] in
private theorem eval_pull (m : Finset (V × V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) :
    eval (pull m) S N = eval m (S.image ordered) (N.map ordered) := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
      simp only [eval,List.map_cons,ih,pull,image_insert]

omit [Fintype V] in
/-- Signed tests agree after the canonical edge conversion. -/
theorem eval_ofOrdered (t : ℕ) (m : Finset (V × V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V))
    (hbudget : S.card + N.length ≤ t+1) :
    eval (ofOrdered t m) S N = eval m (S.image ordered) (N.map ordered) := by
  calc
    _ = eval (pull m) S N := eval_congr fun T hT => by
      rw [ofOrdered,if_pos (hT.trans hbudget)]
      rfl
    _ = _ := eval_pull m S N

omit [Fintype V] in
private theorem image_budget {t : ℕ} {S : Finset (Edge V)} {N : List (Edge V)}
    (hbudget : S.card + N.length ≤ t) :
    (S.image ordered).card + (N.map ordered).length ≤ t := by
  rw [card_image_of_injective _ ordered_injective,List.length_map]
  exact hbudget

omit [Fintype V] in
private theorem inserted_eval_ofOrdered (t : ℕ) (m : Finset (V × V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V)) (e : Edge V)
    (hbudget : S.card + N.length ≤ t) :
    eval (ofOrdered t m) (insert e S) N =
      eval m (insert (ordered e) (S.image ordered)) (N.map ordered) := by
  rw [eval_ofOrdered]
  · rw [image_insert]
  · exact (add_le_add_right (card_insert_le e S) N.length).trans (by omega)

private theorem value_ofOrdered_eq (t : ℕ) (m : Finset (V × V) → ℝ)
    (S : Finset (Edge V)) (N : List (Edge V))
    (hbudget : S.card + N.length ≤ t)
    (hf : feasible (eval m (S.image ordered) (N.map ordered))
      (fun i j => eval m (insert (i,j) (S.image ordered)) (N.map ordered)))
    (i j : V) :
    value (ofOrdered t m) S N i j =
      eval m (insert (i,j) (S.image ordered)) (N.map ordered) := by
  by_cases hij : i < j
  · rw [value,dif_pos hij,inserted_eval_ofOrdered t m S N ⟨(i,j),hij⟩ hbudget]
    rfl
  · by_cases hji : j < i
    · rw [value,dif_neg hij,dif_pos hji,
          inserted_eval_ofOrdered t m S N ⟨(j,i),hji⟩ hbudget]
      exact hf.symm j i
    · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rw [value,dif_neg (lt_irrefl i),dif_neg (lt_irrefl i)]
      exact (hf.diag i).symm

/-- Each ordered signed solution gives a standard Sherali–Adams solution. -/
theorem of_signed {t : ℕ} {m : Finset (V × V) → ℝ}
    (h : Signed t m) : Feasible t (ofOrdered t m) := by
  have htest (S : Finset (Edge V)) (N : List (Edge V))
      (hbudget : S.card + N.length ≤ t) :=
    h.tests (S.image ordered) (N.map ordered) (image_budget hbudget)
  constructor
  · simp [ofOrdered,h.normalized]
  · intro S hS
    simp [ofOrdered,not_le.mpr hS]
  · intro S N _ _ hbudget
    rw [eval_ofOrdered t m S N (by omega)]
    exact (htest S N hbudget).nonneg_q
  · intro S N _ _ hbudget e
    rw [inserted_eval_ofOrdered t m S N e hbudget]
    exact (htest S N hbudget).nonneg_x e.1.1 e.1.2
  · intro S N _ _ hbudget e
    rw [inserted_eval_ofOrdered t m S N e hbudget,
      eval_ofOrdered t m S N (by omega)]
    exact (htest S N hbudget).le_q e.1.1 e.1.2
  · intro S N _ _ hbudget i
    rw [eval_ofOrdered t m S N (by omega)]
    simpa only [value_ofOrdered_eq t m S N hbudget (htest S N hbudget)] using
      (htest S N hbudget).row_sum i
  · intro S N _ _ hbudget f hf
    rw [eval_ofOrdered t m S N (by omega)]
    simpa only [value_ofOrdered_eq t m S N hbudget (htest S N hbudget)] using
      (htest S N hbudget).subtour f hf

/-- The singleton projection of the standard system. -/
def projection (y : Finset (Edge V) → ℝ) (i j : V) : ℝ :=
  value y ∅ [] i j

/-- The symmetric matrix objective. -/
def objective (c x : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, c i j * x i j

/-- The canonical conversion preserves each projected edge value. -/
theorem projection_ofOrdered {t : ℕ} {m : Finset (V × V) → ℝ}
    (h : Signed t m) (i j : V) :
    projection (ofOrdered t m) i j = m {(i,j)} := by
  have hf := h.tests ∅ [] (by simp)
  simpa [projection] using value_ofOrdered_eq t m ∅ [] (by simp) hf i j

/-- The canonical conversion preserves each linear TSP objective. -/
theorem objective_ofOrdered {t : ℕ} {m : Finset (V × V) → ℝ}
    (h : Signed t m) (c : V → V → ℝ) :
    objective c (projection (ofOrdered t m)) =
      objective c (fun i j => m {(i,j)}) := by
  apply congrArg (objective c)
  funext i j
  exact projection_ofOrdered h i j

#print axioms eval_ofOrdered
#print axioms of_signed
#print axioms projection_ofOrdered
#print axioms objective_ofOrdered

end

end StandardSA
