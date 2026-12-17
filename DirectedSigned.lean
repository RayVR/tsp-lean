import DirectedSystems

/-!
Directed sum-of-squares tests imply the lower-level directed Sherali–Adams tests.
-/

namespace DirectedGap

open Finset Localizing LiteralLifting

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def truncate (t : ℕ) (y : Finset (V × V) → ℝ) :
    Finset (V × V) → ℝ := fun U => if U.card ≤ t + 1 then y U else 0

omit [Fintype V] in
private theorem eval_truncate (t : ℕ) (y : Finset (V × V) → ℝ)
    (U : Finset (V × V)) (N : List (V × V))
    (hbudget : U.card + N.length ≤ t) :
    eval (truncate t y) U N = eval y U N := by
  apply eval_congr
  intro S hS
  unfold truncate
  rw [if_pos (by omega)]

omit [Fintype V] in
private theorem eval_insert_truncate (t : ℕ) (y : Finset (V × V) → ℝ)
    (e : V × V) (U : Finset (V × V)) (N : List (V × V))
    (hbudget : U.card + N.length ≤ t) :
    eval (truncate t y) (insert e U) N = eval y (insert e U) N := by
  apply eval_congr
  intro S hS
  unfold truncate
  have hins := card_insert_le e U
  rw [if_pos (by omega)]

private theorem eval_outMass (y : Finset (V × V) → ℝ) (f : V → Bool)
    (U : Finset (V × V)) (N : List (V × V)) :
    eval (fun S => outMass (V := V) f
      (fun u v => y (insert ((u,v) : V × V) S))) U N =
      outMass (V := V) f
        (fun u v => eval y (insert ((u,v) : V × V) U) N) := by
  unfold outMass
  rw [eval_sum]
  apply sum_congr rfl
  intro u _
  rw [eval_sum]
  apply sum_congr rfl
  intro v _
  by_cases h : f u = true ∧ f v = false
  · simp [h,eval_insert]
  · simp [h,eval_zero]

private theorem degree_out_eval {r : ℕ} {y : Finset (V × V) → ℝ}
    (hy : DirectedSOS (V := V) r y) (U : Finset (V × V)) (N : List (V × V))
    (hbudget : U.card + N.length ≤ r - 1) (u : V) :
    (∑ v, eval y (insert ((u,v) : V × V) U) N) = eval y U N := by
  calc
    (∑ v, eval y (insert ((u,v) : V × V) U) N) =
        eval (fun S => ∑ v, y (insert ((u,v) : V × V) S)) U N := by
      rw [eval_sum]
      apply sum_congr rfl
      intro v _
      rw [eval_insert]
    _ = eval y U N := by
      apply eval_congr
      intro S hS
      exact (hy.degree S (by omega) u).2.1

private theorem degree_in_eval {r : ℕ} {y : Finset (V × V) → ℝ}
    (hy : DirectedSOS (V := V) r y) (U : Finset (V × V)) (N : List (V × V))
    (hbudget : U.card + N.length ≤ r - 1) (v : V) :
    (∑ u, eval y (insert ((u,v) : V × V) U) N) = eval y U N := by
  calc
    (∑ u, eval y (insert ((u,v) : V × V) U) N) =
        eval (fun S => ∑ u, y (insert ((u,v) : V × V) S)) U N := by
      rw [eval_sum]
      apply sum_congr rfl
      intro u _
      rw [eval_insert]
    _ = eval y U N := by
      apply eval_congr
      intro S hS
      exact (hy.degree S (by omega) v).2.2

private theorem loop_eval {r : ℕ} {y : Finset (V × V) → ℝ}
    (hy : DirectedSOS (V := V) r y) (U : Finset (V × V)) (N : List (V × V))
    (hbudget : U.card + N.length ≤ r - 1) (u : V) :
    eval y (insert ((u,u) : V × V) U) N = 0 := by
  calc
    eval y (insert ((u,u) : V × V) U) N =
        eval (fun S => y (insert ((u,u) : V × V) S)) U N :=
          (eval_insert y (u,u) U N).symm
    _ = eval (fun _ => 0) U N := by
      apply eval_congr
      intro S hS
      exact (hy.degree S (by omega) u).1
    _ = 0 := eval_zero U N

private theorem raw_tests {t r : ℕ} {y : Finset (V × V) → ℝ}
    (hy : DirectedSOS (V := V) r y) (ht : t < r)
    (U : Finset (V × V)) (N : List (V × V))
    (hbudget : U.card + N.length ≤ t) :
    let x := fun u v => eval y (insert ((u,v) : V × V) U) N
    ATbal (V := V) (eval y U N) x ∧
      (∀ u, (∑ v, x u v) = eval y U N) ∧
      (∀ v, (∑ u, x u v) = eval y U N) := by
  let q := eval y U N
  let x := fun u v => eval y (insert ((u,v) : V × V) U) N
  have hb : U.card + N.length ≤ r - 1 := by omega
  have hq : 0 ≤ q := psd_eval_nonneg hy.psd U N (by omega)
  have hlo (u v : V) : 0 ≤ x u v := by
    rw [show x u v = eval (fun S => y (insert ((u,v) : V × V) S)) U N by
      simp only [x,eval_insert]]
    exact psd_eval_nonneg (hy.lower_box (u,v)) U N hb
  have hhi (u v : V) : x u v ≤ q := by
    change eval y (insert (u,v) U) N ≤ eval y U N
    rw [← eval_insert]
    exact psd_sub_eval_le (hy.upper_box (u,v)) U N hb
  have hout (u : V) : (∑ v, x u v) = q := degree_out_eval hy U N hb u
  have hin (v : V) : (∑ u, x u v) = q := degree_in_eval hy U N hb v
  have hcut (f : V → Bool) (hf : ∃ u v, f u ≠ f v) :
      q ≤ outMass (V := V) f x := by
    have h := psd_eval_nonneg (hy.cuts f hf) U N hb
    rw [eval_sub,eval_outMass] at h
    exact sub_nonneg.mp h
  have hnot (f : V → Bool) (hf : ∃ u v, f u ≠ f v) :
      ∃ u v, (!f u) ≠ !f v := by
    obtain ⟨u,v,huv⟩ := hf
    refine ⟨u,v,?_⟩
    cases hu : f u <;> cases hv : f v <;> simp_all
  have hinCut (f : V → Bool) (hf : ∃ u v, f u ≠ f v) :
      q ≤ ∑ u, ∑ v, if f u = false ∧ f v = true then x u v else 0 := by
    have h := hcut (fun u => !f u) (hnot f hf)
    refine h.trans_eq ?_
    unfold outMass
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    cases hu : f u <;> cases hv : f v <;> simp [hu,hv]
  refine ⟨?_,hout,hin⟩
  exact {
    nonneg_q := hq
    box := fun u v => ⟨hlo u v,hhi u v⟩
    loop := fun u => loop_eval hy U N hb u
    balance := fun u => (hout u).trans (hin u).symm
    outCut := hcut
    inCut := hinCut }

/-- A directed SOS witness gives each lower-level directed SA witness. -/
theorem sa_of_sos {t r : ℕ} {y : Finset (V × V) → ℝ}
    (hy : DirectedSOS r y) (ht : t < r) :
    DirectedSA (V := V) t (fun U => if U.card ≤ t+1 then y U else 0) := by
  change DirectedSA (V := V) t (truncate t y)
  refine {
    normalized := by simp [truncate,hy.normalized]
    truncated := fun U hU => by simp [truncate,show ¬U.card ≤ t+1 by omega]
    tests := ?_ }
  intro U N hbudget
  have hraw := raw_tests hy ht U N hbudget
  have hq := eval_truncate t y U N hbudget
  have hx (u v : V) := eval_insert_truncate t y (u,v) U N hbudget
  rcases hraw with ⟨hat,hout,hin⟩
  rw [hq]
  refine ⟨?_,?_,?_⟩
  · simpa only [hx] using hat
  · intro u
    simpa only [hx] using hout u
  · intro v
    simpa only [hx] using hin v

/-- Truncated arc moments inherit directed SA from the same SOS witness. -/
theorem arc_sa_of_sos {Ω : Type} {t r : ℕ} {R : Ω → V → V}
    {μ : (Ω → ℝ) →ₗ[ℝ] ℝ}
    (hy : DirectedSOS (V := V) r (arcMoment R μ (2*r))) (ht : t < r) :
    DirectedSA (V := V) t (arcMoment R μ (t+1)) := by
  have hsa := sa_of_sos hy ht
  have heq : (fun U => if U.card ≤ t+1 then arcMoment R μ (2*r) U else 0) =
      arcMoment R μ (t+1) := by
    funext U
    unfold arcMoment
    by_cases hU : U.card ≤ t+1
    · rw [if_pos hU,if_pos hU,if_pos (by omega)]
    · rw [if_neg hU,if_neg hU]
  rwa [heq] at hsa

#print axioms sa_of_sos
#print axioms arc_sa_of_sos

end

end DirectedGap
