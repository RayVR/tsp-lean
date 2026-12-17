import HalfCuts
import CombPieces

namespace HalfCuts

open FractionalCuts Finset CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem objective_const (hx : SubtourFeasible x) (b : ℕ) :
    objective (fun _ _ : V => (b : ℝ)) x = (b : ℝ) * Fintype.card V := by
  unfold objective
  simp_rw [← mul_sum, hx.row_sum]
  simp
  ring

theorem objective_ends (hx : SubtourFeasible x) (h : V → ℕ) :
    objective (fun a d => ((h a + h d : ℕ) : ℝ)) x = 2 * ∑ v, (h v : ℝ) := by
  simpa only [Nat.cast_add] using
    objective_potential hx.symm hx.row_sum (fun v => (h v : ℝ))

theorem objective_inside_add_slack (hx : SubtourFeasible x) (S : Finset V) :
    objective (fun a d => (inside S a d : ℝ)) x + slack x S = (S.card : ℝ) - 1 := by
  rw [slack, cutWeight_eq_two_mul_card_sub hx.row_sum]
  simp only [objective, inside, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem,
    univ_inter, crossWeight]
  ring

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
