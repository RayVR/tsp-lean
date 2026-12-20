import EvenComponents
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Rates for independent edge selection

Each rate bounds the number of edges between distinct parts from below.
The polynomial has rational coefficients.
-/

namespace RailBridge.Uniform

/-- Minimum cut size for a shore of the given size in a smallest violation. -/
def width (k : ℕ) : ℕ := if k = 8 then 8 else 6 + 2 * min 2 (k - 1)

/-- A lower bound on the number of edges between `i` parts of a shore. -/
def rate (k d m i : ℕ) : ℕ :=
  max ((i * m + 1) / 2) (3 * i + min 2 (k - i) - d / 2)

def rates (k d m : ℕ) : List ℕ :=
  (List.range (k - 1)).map fun j => rate k d m (j + 2)

def liftTerms (r : ℕ) (l : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  l.map fun (i,c) => (i, c * r / ((r : ℚ) - i))

def terms : List ℕ → List (ℕ × ℚ)
  | [] => [(0,1)]
  | r :: rs =>
    let l := liftTerms r (terms rs)
    (r, -(l.map Prod.snd).sum) :: l

def atQ (rs : List ℕ) : ℚ :=
  ((terms rs).map fun (i,c) => c * (10/13:ℚ)^i).sum

abbrev compareBound (k d m : ℕ) : Prop :=
  ((1 : ℚ) - k / 9) * (2:ℚ)^(d / 6) / 2^d *
    (if m = 6 then 1 else 1 - (1:ℚ) / 2^(m-1)) ≤
    k / 30 * (10/13:ℚ)^d * atQ (rates k d m)


noncomputable def curve (rs : List ℕ) (q : ℝ) : ℝ :=
  ((terms rs).map fun (i,c) => (c : ℝ) * q ^ i).sum

noncomputable def draw {E : Type} [Fintype E] (q : ℝ) (X : Finset E) : ℝ :=
  (1-q) ^ X.card * q ^ (Fintype.card E - X.card)

end RailBridge.Uniform

/-!
# Differential equation for the rate curve

Each step adds a new rate exponent and changes the coefficients of the previous terms.
The new polynomial is equal to `0` at `1` and obeys a linear differential equation.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private def evalTerms (l : List (ℕ × ℚ)) (q : ℝ) : ℝ :=
  (l.map fun (i, c) => (c : ℝ) * q ^ i).sum

private def derivTerms (l : List (ℕ × ℚ)) (q : ℝ) : ℝ :=
  (l.map fun (i, c) => (c : ℝ) * ((i : ℝ) * q ^ (i - 1))).sum

private lemma mem_terms_fst {rs : List ℕ} {p : ℕ × ℚ} (hp : p ∈ terms rs) :
    p.1 = 0 ∨ p.1 ∈ rs := by
  induction rs generalizing p with
  | nil =>
    simp [terms] at hp
    simp [hp]
  | cons t ts ih =>
    simp only [terms, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inr List.mem_cons_self
    · simp only [liftTerms, List.mem_map] at hp
      rcases hp with ⟨p', hp', rfl⟩
      rcases ih hp' with h0 | hmem
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem t hmem)

private lemma evalTerms_one (l : List (ℕ × ℚ)) :
    evalTerms l 1 = ((l.map Prod.snd).sum : ℝ) := by
  induction l with
  | nil => simp [evalTerms]
  | cons p t ih =>
    rcases p with ⟨i, c⟩
    simp only [evalTerms, List.map_cons, List.sum_cons, one_pow, mul_one, Rat.cast_add] at ih ⊢
    rw [ih]

private lemma evalTerms_hasDerivAt (l : List (ℕ × ℚ)) (q : ℝ) :
    HasDerivAt (evalTerms l) (derivTerms l q) q := by
  induction l with
  | nil =>
    simpa [evalTerms, derivTerms] using hasDerivAt_const q (0 : ℝ)
  | cons p t ih =>
    rcases p with ⟨i, c⟩
    have hfun : evalTerms ((i, c) :: t) = fun x => (c : ℝ) * x ^ i + evalTerms t x := by
      funext x
      simp [evalTerms]
    rw [hfun]
    simpa [derivTerms] using ((hasDerivAt_pow i q).const_mul (c : ℝ)).add ih

private lemma mul_deriv_add_eval (r : ℕ) (l : List (ℕ × ℚ)) (q : ℝ) :
    -q * derivTerms l q + (r : ℝ) * evalTerms l q =
      (l.map fun (i, c) => ((r : ℝ) - (i : ℝ)) * (c : ℝ) * q ^ i).sum := by
  induction l with
  | nil => simp [evalTerms, derivTerms]
  | cons p t ih =>
    rcases p with ⟨i, c⟩
    have hq : q * ((i : ℝ) * q ^ (i - 1)) = (i : ℝ) * q ^ i := by
      cases i with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    simp only [evalTerms, derivTerms, List.map_cons, List.sum_cons] at ih ⊢
    linear_combination ih - (c : ℝ) * hq

private lemma liftTerms_ode_sum (r : ℕ) (l : List (ℕ × ℚ)) (q : ℝ)
    (hl : ∀ p ∈ l, p.1 ≠ r) :
    ((liftTerms r l).map fun (i, c) => ((r : ℝ) - (i : ℝ)) * (c : ℝ) * q ^ i).sum =
      (r : ℝ) * evalTerms l q := by
  induction l with
  | nil => simp [liftTerms, evalTerms]
  | cons p t ih =>
    rcases p with ⟨i, c⟩
    have hi : i ≠ r := hl (i, c) List.mem_cons_self
    have hne : (r : ℝ) - (i : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hi.symm)
    simp only [liftTerms, evalTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih fun p hp => hl p (List.mem_cons_of_mem _ hp)]
    push_cast
    rw [mul_div_cancel₀ _ hne]
    ring

theorem curve_step {r : ℕ} {rs : List ℕ} (hr : 0 < r) (hrs : ∀ t ∈ rs, r < t) :
    curve (r :: rs) 1 = 0 ∧ Continuous (curve (r :: rs)) ∧
      ∀ q : ℝ, 0 < q → ∃ a : ℝ,
        HasDerivAt (curve (r :: rs)) a q ∧
        -q * a = (r:ℝ) * (curve rs q - curve (r :: rs) q) := by
  refine ⟨?_, ?_, ?_⟩
  · change evalTerms (terms (r :: rs)) 1 = 0
    rw [evalTerms_one]
    simp [terms]
  · exact Differentiable.continuous fun q =>
      (evalTerms_hasDerivAt (terms (r :: rs)) q).differentiableAt
  · intro q _
    refine ⟨derivTerms (terms (r :: rs)) q, evalTerms_hasDerivAt (terms (r :: rs)) q, ?_⟩
    have hl : ∀ p ∈ terms rs, p.1 ≠ r := by
      intro p hp
      rcases mem_terms_fst hp with h0 | hmem
      · omega
      · exact Nat.ne_of_gt (hrs p.1 hmem)
    have hode : -q * derivTerms (terms (r :: rs)) q + (r : ℝ) * curve (r :: rs) q =
        (r : ℝ) * curve rs q := by
      change -q * derivTerms (terms (r :: rs)) q + (r : ℝ) * evalTerms (terms (r :: rs)) q =
        (r : ℝ) * evalTerms (terms rs) q
      rw [mul_deriv_add_eval]
      simp only [terms, List.map_cons, List.sum_cons, sub_self, zero_mul, zero_add]
      exact liftTerms_ode_sum r (terms rs) q hl
    linarith

theorem curve_one (q : ℝ) : curve [] q = 1 := by
  simp [curve, terms]

theorem atQ_eq (rs : List ℕ) : (atQ rs : ℝ) = curve rs (10 / 13) := by
  unfold atQ curve
  induction terms rs with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨i, c⟩
    simp [ih]

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.curve_step
#print axioms RailBridge.Uniform.curve_one
#print axioms RailBridge.Uniform.atQ_eq

/-!
# Scalar comparison

A comparison of derivatives gives a bound on the full interval.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

/-- Compare two continuous functions on `(0, 1]` from their differential inequalities. -/
theorem scalar_compare {F B C : ℝ → ℝ} {r : ℕ}
    (hF : Continuous F) (hB : Continuous B)
    (hEnd : B 1 ≤ F 1)
    (h : ∀ q : ℝ, 0 < q → q < 1 → ∃ a b : ℝ,
       HasDerivAt F a q ∧ HasDerivAt B b q ∧
        (r:ℝ) * (C q - F q) ≤ -q * a ∧
        -q * b ≤ (r:ℝ) * (C q - B q)) :
    ∀ q : ℝ, 0 < q → q ≤ 1 → B q ≤ F q := by
  let f : ℝ → ℝ := fun q => (B q - F q) / q ^ r
  have hfCont : ContinuousOn f (Set.Ioc 0 1) :=
    (hB.continuousOn.sub hF.continuousOn).div (continuousOn_pow r)
      fun x hx => pow_ne_zero r hx.1.ne'
  have hfDeriv : ∀ x ∈ interior (Set.Ioc (0 : ℝ) 1),
      HasDerivWithinAt f (deriv f x) (interior (Set.Ioc (0 : ℝ) 1)) x ∧ 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Ioc] at hx
    obtain ⟨a, b, ha, hb, hFa, hBb⟩ := h x hx.1 hx.2
    have hd : HasDerivAt f
        (((b - a) * x ^ r - (B x - F x) * ((r : ℝ) * x ^ (r - 1))) / (x ^ r) ^ 2) x :=
      (hb.sub ha).div (hasDerivAt_pow r x) (pow_ne_zero r hx.1.ne')
    refine ⟨?_, ?_⟩
    · rw [hd.deriv]
      exact hd.hasDerivWithinAt
    · rw [hd.deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hpow : (r : ℝ) * x ^ (r - 1) * x = (r : ℝ) * x ^ r := by
        cases r with
        | zero => simp
        | succ k => simp [pow_succ]; ring
      have hmul : 0 ≤ x * ((b - a) * x ^ r - (B x - F x) * ((r : ℝ) * x ^ (r - 1))) := by
        have hdiff : 0 ≤ x * (b - a) - (r : ℝ) * (B x - F x) := by linarith
        have heq : x * ((b - a) * x ^ r - (B x - F x) * ((r : ℝ) * x ^ (r - 1))) =
            x ^ r * (x * (b - a) - (r : ℝ) * (B x - F x)) := by
          linear_combination -(B x - F x) * hpow
        rw [heq]
        exact mul_nonneg (pow_nonneg hx.1.le r) hdiff
      exact nonneg_of_mul_nonneg_right hmul hx.1
  have hfMono : MonotoneOn f (Set.Ioc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1) hfCont
      (fun x hx => (hfDeriv x hx).1) (fun x hx => (hfDeriv x hx).2)
  intro q hq0 hq1
  have hle : f q ≤ f 1 := hfMono ⟨hq0, hq1⟩ ⟨zero_lt_one, le_rfl⟩ hq1
  have hdiv : (B q - F q) / q ^ r ≤ 0 := by
    refine hle.trans ?_
    simp [f, hEnd]
  have hsub : B q - F q ≤ 0 * q ^ r := (div_le_iff₀ (pow_pos hq0 r)).mp hdiv
  linarith

#print axioms scalar_compare

end
end RailBridge.Uniform
