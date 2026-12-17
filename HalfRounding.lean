import HalfCuts
import CombPieces

namespace HalfCuts

open FractionalCuts Finset CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

private theorem objective_const (hx : SubtourFeasible x) (b : ℕ) :
    objective (fun _ _ : V => (b : ℝ)) x = (b : ℝ) * Fintype.card V := by
  unfold objective
  simp_rw [← mul_sum, hx.row_sum]
  simp
  ring

private theorem objective_ends (hx : SubtourFeasible x) (h : V → ℕ) :
    objective (fun a d => ((h a + h d : ℕ) : ℝ)) x = 2 * ∑ v, (h v : ℝ) := by
  have hcol (d : V) : ∑ a, x a d = 2 := by
    calc
      (∑ a, x a d) = ∑ a, x d a := by
        apply sum_congr rfl
        intro a _
        exact hx.symm a d
      _ = 2 := hx.row_sum d
  have hfirst : objective (fun a _ => (h a : ℝ)) x = ∑ v, (h v : ℝ) := by
    unfold objective
    simp_rw [← mul_sum, hx.row_sum]
    rw [← sum_mul]
    ring
  have hsecond : objective (fun _ d => (h d : ℝ)) x = ∑ v, (h v : ℝ) := by
    unfold objective
    rw [sum_comm]
    simp_rw [← mul_sum, hcol]
    rw [← sum_mul]
    ring
  rw [show (fun a d => ((h a + h d : ℕ) : ℝ)) =
      (fun a d => (h a : ℝ) + (h d : ℝ)) by funext a d; simp]
  rw [objective_add, hfirst, hsecond]
  ring

private theorem objective_inside_add_slack (hx : SubtourFeasible x) (S : Finset V) :
    objective (fun a d => (inside S a d : ℝ)) x + slack x S = (S.card : ℝ) - 1 := by
  have hrows : ∑ a ∈ S, ∑ d, x a d = 2 * (S.card : ℝ) := by
    simp_rw [hx.row_sum]
    simp
    ring
  have hpartition :
      (∑ a ∈ S, ∑ d ∈ S, x a d) + cutWeight x S = 2 * (S.card : ℝ) := by
    rw [cutWeight]
    unfold crossWeight
    calc
      (∑ a ∈ S, ∑ d ∈ S, x a d) + ∑ a ∈ S, ∑ d ∈ Sᶜ, x a d =
          ∑ a ∈ S, ((∑ d ∈ S, x a d) + ∑ d ∈ Sᶜ, x a d) := by
            rw [sum_add_distrib]
      _ = ∑ a ∈ S, ∑ d, x a d := by
            apply sum_congr rfl
            intro a _
            exact sum_add_sum_compl S (x a)
      _ = 2 * (S.card : ℝ) := hrows
  have hsplit (a d : V) :
      (if a ∈ S ∧ d ∈ S then x a d else 0) =
        if a ∈ S then (if d ∈ S then x a d else 0) else 0 := by
    by_cases ha : a ∈ S <;> by_cases hd : d ∈ S <;> simp [ha, hd]
  unfold objective inside slack
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, hsplit]
  have hcollapse (a : V) :
      (∑ d, if a ∈ S then (if d ∈ S then x a d else 0) else 0) =
        if a ∈ S then (∑ d, if d ∈ S then x a d else 0) else 0 := by
    by_cases ha : a ∈ S <;> simp [ha]
  simp_rw [hcollapse]
  rw [← sum_filter]
  have hset : (univ.filter fun a : V => a ∈ S) = S := by ext; simp
  rw [hset]
  have hinner : (∑ a ∈ S, ∑ d, if d ∈ S then x a d else 0) =
      ∑ a ∈ S, ∑ d ∈ S, x a d := by
    apply sum_congr rfl
    intro a _
    rw [← sum_filter]
    rw [hset]
  rw [hinner]
  linarith

theorem coeff_value (hx : SubtourFeasible x) (L : List (Finset V)) (h : V → ℕ) (b : ℕ)
    (hl : ∀ S ∈ L, large S) :
    objective (fun a d => (coeff L h b a d : ℝ)) x + (L.map (slack x)).sum =
      (rhs L h b : ℝ) := by
  induction L with
  | nil =>
      simp only [coeff, List.map_nil, List.sum_nil, add_zero, rhs]
      rw [show (fun a d => ((b + h a + h d : ℕ) : ℝ)) =
          (fun a d => (b : ℝ) + ((h a + h d : ℕ) : ℝ)) by
            funext a d
            push_cast
            ring]
      rw [objective_add, objective_const hx b, objective_ends hx h]
      simp
  | cons S L ih =>
      have htail : ∀ T ∈ L, large T := by
        intro T hT
        exact hl T (by simp [hT])
      have hrec := ih htail
      have hins := objective_inside_add_slack hx S
      have hlarge : large S := hl S (by simp)
      have hcard : 1 ≤ S.card := by
        unfold large at hlarge
        omega
      have hrhs : (rhs (S :: L) h b : ℝ) = (rhs L h b : ℝ) + S.card - 1 := by
        simp only [rhs, List.map_cons, List.sum_cons]
        push_cast [Nat.cast_sub hcard]
        ring
      rw [show (fun a d => (coeff (S :: L) h b a d : ℝ)) =
          (fun a d => (coeff L h b a d : ℝ) + (inside S a d : ℝ)) by
            funext a d
            simp [coeff]
            ring]
      rw [objective_add]
      simp only [List.map_cons, List.sum_cons]
      rw [hrhs]
      linarith

#print axioms coeff_value

private theorem coefficient_split (L : List (Finset V)) (h : V → ℕ) (b : ℕ) :
    objective (fun a d => (coeff L h b a d : ℝ)) x =
      2 * objective (fun a d => ((coeff L h b a d / 2 : ℕ) : ℝ)) x +
        objective (penalty L h b) x := by
  rw [show (fun a d => (coeff L h b a d : ℝ)) =
      (fun a d => 2 * ((coeff L h b a d / 2 : ℕ) : ℝ) + penalty L h b a d) by
        funext a d
        unfold penalty
        norm_cast
        omega]
  rw [objective_add, objective_mul]

omit [DecidableEq V] in
private theorem rhs_split (L : List (Finset V)) (h : V → ℕ) (b : ℕ) :
    (rhs L h b : ℝ) = 2 * ((rhs L h b / 2 : ℕ) : ℝ) + (rhs L h b % 2 : ℕ) := by
  norm_cast
  omega

theorem before_round (hx : SubtourFeasible x) (L : List (Finset V)) (h : V → ℕ) (b : ℕ)
    (hl : ∀ S ∈ L, large S) :
    2 * objective (fun a d => ((coeff L h b a d / 2 : ℕ) : ℝ)) x ≤ (rhs L h b : ℝ) := by
  have hpenalty := objective_nonneg_of_entries hx
    (c := penalty L h b) (fun _ _ => Nat.cast_nonneg _)
  have hslacks : 0 ≤ (L.map (slack x)).sum := by
    refine List.sum_nonneg fun z hz => ?_
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hs,ht⟩ := hl S hS
    have ha : S.Nonempty := card_pos.mp (by omega)
    have hb : S ≠ univ := fun he => by simp [he] at ht
    unfold slack
    linarith [hx.subtour S ha hb]
  linarith [coeff_value hx L h b hl,coefficient_split (x := x) L h b]

theorem rounded_iff (hx : SubtourFeasible x) :
    Feasible x ↔
      ∀ (L : List (Finset V)) (h : V → ℕ) (b : ℕ),
        (∀ S ∈ L, large S) →
          objective (fun a d => ((coeff L h b a d / 2 : ℕ) : ℝ)) x ≤
            ((rhs L h b / 2 : ℕ) : ℝ) := by
  constructor
  · intro hfeasible L h b hl
    have hvalue := coeff_value hx L h b hl
    have hcoeff := coefficient_split (x := x) L h b
    have hrhs := rhs_split (V := V) L h b
    by_cases heven : rhs L h b % 2 = 0
    · norm_num [heven] at hrhs
      linarith [before_round hx L h b hl]
    · have hmod := Nat.mod_lt (rhs L h b) (by omega : 0 < 2)
      have hone : rhs L h b % 2 = 1 := by omega
      have hodd : Odd (rhs L h b) := Nat.odd_iff.mpr hone
      have hhalf := hfeasible.2 L h b hl hodd
      norm_num [hone] at hrhs
      linarith
  · intro hrounded
    refine ⟨hx, ?_⟩
    intro L h b hl hodd
    have hvalue := coeff_value hx L h b hl
    have hcoeff := coefficient_split (x := x) L h b
    have hrhs := rhs_split (V := V) L h b
    have hhalf := hrounded L h b hl
    have hone : rhs L h b % 2 = 1 := Nat.odd_iff.mp hodd
    norm_num [hone] at hrhs
    linarith

#print axioms rounded_iff

end HalfCuts
