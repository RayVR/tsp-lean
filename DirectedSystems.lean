import BalancedProtection
import SubtourSquares

/-!
Each directed edge has one Boolean variable. Diagonal variables are zero.
The standard asymmetric tour relaxation requires one arc in and one arc out at each vertex.
The two systems below use the same first moments and the same subtour inequalities.
-/

namespace DirectedGap
open Finset Localizing LiteralLifting SubtourSquares

noncomputable section

variable {V Ω : Type} [Fintype V] [DecidableEq V]

/-- The mass out of the set with color `true`. -/
def outMass (f : V → Bool) (x : V → V → ℝ) : ℝ :=
  ∑ u, ∑ v, if f u = true ∧ f v = false then x u v else 0

/-- The standard level-`t` Sherali–Adams system with directed degree equations. -/
structure DirectedSA (t : ℕ) (y : Finset (V × V) → ℝ) : Prop where
  normalized : y ∅ = 1
  truncated : ∀ U, t+1 < U.card → y U = 0
  tests : ∀ U N, U.card + N.length ≤ t →
    let x := fun u v => eval y (insert (u,v) U) N
    ATbal (eval y U N) x ∧
    (∀ u, (∑ v, x u v) = eval y U N) ∧
    (∀ v, (∑ u, x u v) = eval y U N)

/-- The standard order-`d` sum-of-squares system with directed degree equations. -/
structure DirectedSOS (d : ℕ) (y : Finset (V × V) → ℝ) : Prop where
  normalized : y ∅ = 1
  truncated : ∀ U, 2*d < U.card → y U = 0
  psd : PSD d y
  lower_box : ∀ e, PSD (d-1) fun U => y (insert e U)
  upper_box : ∀ e, PSD (d-1) fun U => y U - y (insert e U)
  degree : ∀ U, U.card ≤ 2*d-1 → ∀ u,
    y (insert (u,u) U) = 0 ∧
    (∑ v, y (insert (u,v) U)) = y U ∧
    (∑ v, y (insert (v,u) U)) = y U
  cuts : ∀ f : V → Bool, (∃ u v, f u ≠ f v) →
    PSD (d-1) fun U => outMass f (fun u v => y (insert (u,v) U)) - y U

variable (R : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)

/-- Each assignment comes from a successor map. -/
def hit (r : V → V) (u v : V) : ℝ := if r u = v then 1 else 0

/-- Moments of the assignments with the specified degree limit. -/
def arcMoment (d : ℕ) (U : Finset (V × V)) : ℝ :=
  if U.card ≤ d then μ (fun s => pointMoments (hit (R s)) U) else 0

theorem hit_moment (r : V → V) (U : Finset (V × V)) :
    pointMoments (hit r) U = if ∀ e ∈ U, r e.1 = e.2 then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun e he => if_pos (h e he)
  · push_neg at h
    obtain ⟨e,he,hne⟩ := h
    exact prod_eq_zero he (if_neg hne)

theorem hit_insert (r : V → V) (e : V × V) (U : Finset (V × V)) :
    pointMoments (hit r) (insert e U) = hit r e.1 e.2 * pointMoments (hit r) U := by
  simp only [hit_moment, forall_mem_insert]
  by_cases h : r e.1 = e.2 <;> simp [hit,h]

theorem hit_union (r : V → V) (U W : Finset (V × V)) :
    pointMoments (hit r) (U ∪ W) =
      pointMoments (hit r) U * pointMoments (hit r) W := by
  simp only [hit_moment, forall_mem_union]
  split_ifs <;> simp <;> tauto

theorem hit_out (r : V → V) (u : V) : (∑ v, hit r u v) = 1 := by
  simp [hit]

theorem hit_in (r : V → V) (hr : Function.Bijective r) (v : V) :
    (∑ u, hit r u v) = 1 := by
  simpa [hit] using Equiv.sum_comp (Equiv.ofBijective r hr) (fun u => if u = v then (1:ℝ) else 0)

theorem outMass_hit (r : V → V) (f : V → Bool) :
    outMass f (hit r) = ∑ u, if f u = true ∧ f (r u) = false then (1:ℝ) else 0 := by
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single (r u)]
  · simp [hit]
  · intro v _ hv
    simp [hit,Ne.symm hv]
  · simp

theorem outMass_linear (r : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (q : Ω → ℝ) (f : V → Bool) :
    outMass f (fun u v => μ (fun S => q S * hit (r S) u v)) =
      μ (fun S => q S * outMass f (hit (r S))) := by
  unfold outMass
  have h (u v : V) :
      (if f u = true ∧ f v = false then μ (fun S => q S * hit (r S) u v) else 0) =
        μ (fun S => q S * (if f u = true ∧ f v = false then hit (r S) u v else 0)) := by
    by_cases hf : f u = true ∧ f v = false
    · simp [hf]
    · simp [hf,show (fun _ : Ω => (0:ℝ)) = 0 from rfl]
  simp_rw [h,← map_sum]
  apply congr_arg μ
  funext S
  simp only [sum_apply, mul_sum]

private theorem eval_linear {E : Type*} [DecidableEq E]
    (μ : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : Ω → Finset E → ℝ) (U : Finset E) (N : List E) :
    eval (fun T => μ (fun s => F s T)) U N = μ (fun s => eval (F s) U N) := by
  induction N generalizing U with
  | nil => rfl
  | cons e N ih =>
    simp only [eval, ih]
    exact (map_sub μ _ _).symm

omit [Fintype V] in
theorem eval_arcMoment (R : Ω → V → V) (μ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    {d : ℕ} {U : Finset (V × V)} {N : List (V × V)} (hdeg : U.card + N.length ≤ d) :
    eval (arcMoment R μ d) U N =
      μ (fun s => eval (pointMoments (hit (R s))) U N) := by
  calc eval (arcMoment R μ d) U N
      = eval (fun T => μ (fun s => pointMoments (hit (R s)) T)) U N := by
          refine eval_congr fun T hT => ?_
          unfold arcMoment
          exact if_pos (le_trans hT hdeg)
    _ = μ (fun s => eval (pointMoments (hit (R s))) U N) :=
          eval_linear μ (fun s => pointMoments (hit (R s))) U N

theorem eval_hit_insert (r : V → V) (e : V × V) (U : Finset (V × V)) (N : List (V × V)) :
    eval (pointMoments (hit r)) (insert e U) N =
      hit r e.1 e.2 * eval (pointMoments (hit r)) U N := by
  induction N generalizing U with
  | nil =>
    exact hit_insert r e U
  | cons f N ih =>
    simp only [eval]
    rw [Finset.insert_comm f e U, ih U, ih (insert f U), mul_sub]

theorem eval_hit_nonneg (r : V → V) (U : Finset (V × V)) (N : List (V × V)) :
    0 ≤ eval (pointMoments (hit r)) U N := by
  induction N generalizing U with
  | nil =>
    simp only [eval, hit_moment]
    split_ifs <;> norm_num
  | cons e N ih =>
    have hstep :
        eval (pointMoments (hit r)) U (e :: N) =
          (1 - hit r e.1 e.2) * eval (pointMoments (hit r)) U N := by
      rw [eval, eval_hit_insert]
      ring
    rw [hstep]
    refine mul_nonneg ?_ (ih U)
    unfold hit
    split_ifs <;> norm_num

end
end DirectedGap
