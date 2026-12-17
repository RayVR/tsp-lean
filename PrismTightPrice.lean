import PrismPrice

/-!
Sharp lower bound on the tight column face of an odd prism.
-/

namespace PrismTightPrice

open LiteralLifting LiftedSubtour PrismSigned PrismDefect PrismPrice

section Definitions

variable {I : Type*} [DecidableEq I]

/-- Budget condition for arc set `S` at depth `k` on the tight face. -/
def tightOk (d : ℕ) (S : Finset (P I × P I)) (k : ℕ) : Prop :=
  S.card + k ≤ d

/-- Child arc set with the horizontal arc from `u` to `v` on layer `true`. -/
def tightChild (S : Finset (P I × P I)) (u v : I) : Finset (P I × P I) :=
  insert (horizArc true u v) S

end Definitions

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem insert_vert_eq
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ d) (u : I) :
    m (insert (vertArc true u) S) = m S := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [vertArc, hm0] using hvert u
  | @insert f T hf ih =>
    have hT : T.card + 1 ≤ d := by
      rwa [Finset.card_insert_of_not_mem hf] at hS
    have hprev : m (insert (vertArc true u) T) = m T := ih (by omega)
    have hF := hfeas T [vertArc true u] (by simpa using hT)
    have hq : eval m T [vertArc true u] = 0 := by
      simp [eval, hprev]
    have hge : 0 ≤ eval m (insert f T) [vertArc true u] := hF.nonneg_x f.1 f.2
    have hle : eval m (insert f T) [vertArc true u] ≤ 0 := by
      simpa [hq] using hF.le_q f.1 f.2
    have hzero : eval m (insert f T) [vertArc true u] = 0 := le_antisymm hle hge
    simp only [eval] at hzero
    exact (sub_eq_zero.mp hzero).symm

private theorem row_sum_eq
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ d) (u : I) :
    ∑ v : I, horiz m true S u v = m S - diag m true S u := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simpa using hS)
  have hrow : ∑ w : P I, m (insert ((u, true), w) S) = 2 * m S := hF.row_sum (u, true)
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool] at hrow
  have hother :
      m (insert (vertArc true u) S) + diag m true S u =
        ∑ j : I, m (insert ((u, true), (j, false)) S) :=
    Finset.add_sum_erase Finset.univ (fun j => m (insert ((u, true), (j, false)) S))
      (Finset.mem_univ u)
  rw [← hother, insert_vert_eq m d hm0 hvert hfeas hS u] at hrow
  have h1 : ∑ v : I, horiz m true S u v = 2 * m S - (m S + diag m true S u) :=
    eq_sub_of_add_eq hrow
  rw [h1, two_mul, add_sub_add_left_eq_sub]

private theorem sum_child_insert_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d)
    (u : I) (A : Finset I) (e : P I × P I) :
    ∑ v ∈ A, m (insert e (tightChild S u v)) ≤ m (insert e S) := by
  set T : Finset (P I × P I) := insert e S
  have hT : T.card ≤ d := le_trans (Finset.card_insert_le e S) hS
  have hF : feasible (m T) (fun p q => m (insert (p, q) T)) :=
    hfeas T [] (by simpa using hT)
  have hcongr : ∑ v ∈ A, m (insert e (tightChild S u v)) = ∑ v ∈ A, horiz m true T u v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [tightChild, horiz, T]
    rw [Finset.insert_comm]
  have hsub : ∑ v ∈ A, horiz m true T u v ≤ ∑ v : I, horiz m true T u v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hF.nonneg_x (u, true) (v, true)
  have hdiag : 0 ≤ diag m true T u :=
    Finset.sum_nonneg fun j _ => hF.nonneg_x (u, true) (j, false)
  have hrow := row_sum_eq m d hm0 hvert hfeas hT u
  rw [hcongr]
  exact le_trans hsub (hrow ▸ sub_le_self (m T) hdiag)

end Helpers

section Main

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- On the tight face, each conditioned vertical gap is `0`. -/
theorem vertGap_eq_zero
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ d) (u : I) :
    vertGap m true S u = 0 := by
  rw [vertGap, insert_vert_eq m d hm0 hvert hfeas hS u, sub_self]

/-- Signed feasibility on the tight face obeys `OddDefect.Hypotheses`. -/
theorem hypotheses
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    OddDefect.Hypotheses m (vertGap m true) (diag m true) (horiz m true)
      tightChild (tightOk d) where
  nonneg_mass := fun S k hok =>
    (hfeas S [] (by unfold tightOk at hok; simp only [List.length_nil, add_zero]; omega)).nonneg_q
  nonneg_vertGap := fun S k hok u => by
    rw [vertGap_eq_zero m d hm0 hvert hfeas (by unfold tightOk at hok; omega) u]
  nonneg_diag := fun S k hok u => by
    have hF := hfeas S [] (by unfold tightOk at hok; simp only [List.length_nil, add_zero]; omega)
    exact Finset.sum_nonneg fun j _ => hF.nonneg_x (u, true) (j, false)
  nonneg_horiz := fun S k hok u v =>
    (hfeas S [] (by unfold tightOk at hok; simp only [List.length_nil, add_zero]; omega)).nonneg_x
      (u, true) (v, true)
  horiz_symm := fun S k hok u v =>
    (hfeas S [] (by unfold tightOk at hok; simp only [List.length_nil, add_zero]; omega)).symm
      (u, true) (v, true)
  horiz_diag := fun S k hok u =>
    (hfeas S [] (by unfold tightOk at hok; simp only [List.length_nil, add_zero]; omega)).diag
      (u, true)
  row_sum := fun S k hok u => by
    have hS : S.card ≤ d := by unfold tightOk at hok; omega
    rw [vertGap_eq_zero m d hm0 hvert hfeas hS u, add_zero]
    exact row_sum_eq m d hm0 hvert hfeas hS u
  child_ok := fun S k hok u v _ => by
    unfold tightOk at hok ⊢
    have hle := Finset.card_insert_le (horizArc true u v) S
    dsimp only [tightChild]
    omega
  child_vertGap := fun S k hok u v _ => by
    unfold tightOk at hok
    have hle := Finset.card_insert_le (horizArc true u v) S
    exact vertGap_eq_zero m d hm0 hvert hfeas (by dsimp only [tightChild]; omega) u
  child_horiz := fun S _ _ u v _ => by
    rw [horiz, tightChild,
      Finset.insert_eq_of_mem (Finset.mem_insert_self (horizArc true u v) S)]
  mass_le_split := fun S k hok R u hu => by
    have hS : S.card ≤ d := by unfold tightOk at hok; omega
    have hF := hfeas S [] (by simpa using hS)
    have hrow := row_sum_eq m d hm0 hvert hfeas hS u
    have hvg := vertGap_eq_zero m d hm0 hvert hfeas hS u
    have hmass : m S = diag m true S u + ∑ v : I, horiz m true S u v := by
      rw [hrow, add_sub_cancel]
    have hpart :
        ∑ v : I, horiz m true S u v =
          (∑ v ∈ Rᶜ, horiz m true S u v) + ∑ v ∈ R.erase u, m (tightChild S u v) := by
      have hcompl := Finset.sum_add_sum_compl R (fun v => horiz m true S u v)
      have herase := Finset.add_sum_erase R (fun v => horiz m true S u v) hu
      dsimp only at herase
      have hdiag0 : horiz m true S u u = 0 := hF.diag (u, true)
      rw [hdiag0, zero_add] at herase
      rw [← hcompl, ← herase, add_comm]
      rfl
    rw [hmass, hpart, OddDefect.loss, hvg, zero_add, ← add_assoc]
  loss_sum_le := fun S k hok R u _ i _ => by
    have hS1 : S.card + 1 ≤ d := by unfold tightOk at hok; omega
    have hv : ∑ v ∈ R.erase u, vertGap m true (tightChild S u v) i ≤ vertGap m true S i := by
      rw [vertGap_eq_zero m d hm0 hvert hfeas (by omega) i]
      have hzero : ∀ v ∈ R.erase u, vertGap m true (tightChild S u v) i = 0 := fun v _ =>
        vertGap_eq_zero m d hm0 hvert hfeas
          (le_trans (Finset.card_insert_le (horizArc true u v) S) hS1) i
      rw [Finset.sum_eq_zero hzero]
    have hd : ∑ v ∈ R.erase u, diag m true (tightChild S u v) i ≤ diag m true S i := by
      unfold diag
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        sum_child_insert_le m d hm0 hvert hfeas hS1 u (R.erase u) (diagArc true i j)
    have hh :
        ∑ v ∈ R.erase u, ∑ w ∈ Rᶜ, horiz m true (tightChild S u v) i w ≤
          ∑ w ∈ Rᶜ, horiz m true S i w := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun w _ =>
        sum_child_insert_le m d hm0 hvert hfeas hS1 u (R.erase u) (horizArc true i w)
    simp only [OddDefect.loss, Finset.sum_add_distrib]
    exact add_le_add (add_le_add hv hd) hh

/-- On the tight face of an odd prism, `diagSum` is `1` or more. -/
theorem diagSum_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ diagSum (baseProj m) := by
  have hok0 : tightOk d (∅ : Finset (P I × P I)) d := by
    simp [tightOk]
  have hmain := OddDefect.mass_le_sum_univ (hypotheses m d hm0 hvert hfeas) d ∅ hok0 hcard
  simpa [hm0, vertGap, diag, vertArc, diagArc, hvert, diagSum, baseProj] using hmain

/-- On the tight face of an odd prism, each lift of budget `d` obeys the cost bound. -/
theorem cost_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (α β : ℝ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hα : 0 ≤ α) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hv : vertGapSum (baseProj m) = 0 := by
    simp [vertGapSum, baseProj, hvert]
  have hdiag : (1 : ℝ) ≤ diagSum (baseProj m) := diagSum_ge_one m d hcard hm0 hvert hfeas
  have hα_mul : α ≤ α * diagSum (baseProj m) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdiag hα
  rw [cost_eq α β (baseProj m) hx, hv, mul_zero, add_zero]
  exact add_le_add_left hα_mul ((α + β) * (Fintype.card I : ℝ))

/-- On the tight face of an odd prism, each lift of budget `d` has a cost of `4 * Fintype.card I + 1` or more. -/
theorem objective_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hvert : ∀ i : I, m {((i, true), (i, false))} = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
  have hmain := cost_ge m d 1 3 hcard hm0 hvert hfeas zero_le_one
  have h4 : (1 : ℝ) + 3 = 4 := by
    exact_mod_cast (show (1 : ℕ) + 3 = 4 by rfl)
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) + (if u.1 = v.1 then 0 else (3 : ℝ))) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1, baseProj]
  rw [h4, hcongr] at hmain
  exact hmain

#print axioms vertGap_eq_zero
#print axioms hypotheses
#print axioms diagSum_ge_one
#print axioms cost_ge
#print axioms objective_ge

end Main

end PrismTightPrice
