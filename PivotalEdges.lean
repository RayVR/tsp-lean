import PercolationRates

/-!
# Properties of draw

The probability of deletion is `q` for each edge.
If the event is independent of the edges in `D`, their absence gives a factor of `q ^ D.card`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem draw_nonneg {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 1) (X : Finset E) :
    0 ≤ draw q X :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr h') _) (pow_nonneg h _)

omit [Fintype V] [DecidableEq V] in
theorem draw_sum (q : ℝ) : ∑ X : Finset E, draw q X = 1 := by
  have h := Finset.prod_add (fun _ : E => (1 - q : ℝ)) (fun _ : E => q) (univ : Finset E)
  simp only [sub_add_cancel, prod_const_one, powerset_univ, prod_const,
    card_sdiff (subset_univ _), card_univ] at h
  simpa [draw] using h.symm

omit [Fintype V] [DecidableEq V] in
private lemma draw_pair (q : ℝ) {X : Finset E} {e : E} (he : e ∉ X) :
    q * (draw q X + draw q (insert e X)) = draw q X := by
  have hle : X.card + 1 ≤ Fintype.card E := by
    simpa [card_insert_of_not_mem he] using card_le_univ (insert e X)
  have hsub : Fintype.card E - X.card = (Fintype.card E - (X.card + 1)) + 1 := by omega
  rw [draw, draw, card_insert_of_not_mem he, hsub, pow_succ, pow_succ]
  ring

omit [Fintype V] [DecidableEq V] in
private lemma sum_univ_pair (e : E) (f : Finset E → ℝ) :
    ∑ X : Finset E, f X = ∑ X ∈ (univ.erase e).powerset, (f X + f (insert e X)) := by
  have h : (univ : Finset (Finset E)) = (insert e (univ.erase e)).powerset := by
    rw [insert_erase (mem_univ e), powerset_univ]
  rw [h, sum_powerset_insert (not_mem_erase e univ), sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
private lemma draw_off_one (q : ℝ) (P : Finset E → Prop) (e : E)
    (he : ∀ X, P (insert e X) ↔ P X) :
    mass (draw q) (fun X => P X ∧ e ∉ X) = q * mass (draw q) P := by
  classical
  rw [mass, mass, sum_univ_pair e, sum_univ_pair e, mul_sum]
  refine sum_congr rfl fun X hX => ?_
  have hXe : e ∉ X := fun h => not_mem_erase e univ (mem_powerset.mp hX h)
  have hmem : e ∈ insert e X := mem_insert_self e X
  by_cases hP : P X
  · have hPi : P (insert e X) := (he X).mpr hP
    simp [hP, hPi, hXe, hmem, draw_pair q hXe]
  · have hPi : ¬ P (insert e X) := fun h => hP ((he X).mp h)
    simp [hP, hPi]

omit [Fintype V] [DecidableEq V] in
theorem draw_off (q : ℝ) (P : Finset E → Prop) (D : Finset E)
    (hp : ∀ X e, e ∈ D → (P (insert e X) ↔ P X)) :
    mass (draw q) (fun X => P X ∧ Disjoint X D) = q^D.card * mass (draw q) P := by
  induction D using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hstep :
        (fun X => P X ∧ Disjoint X (insert a s)) = (fun X => (P X ∧ Disjoint X s) ∧ a ∉ X) := by
      funext X
      exact propext (by simp [disjoint_insert_right, and_assoc, and_comm, and_left_comm])
    rw [hstep, draw_off_one q (fun X => P X ∧ Disjoint X s) a]
    · rw [ih (fun X e he => hp X e (mem_insert_of_mem he)), card_insert_of_not_mem ha, pow_succ']
      ring
    · intro X
      rw [hp X a (mem_insert_self a s), disjoint_insert_left]
      simp [ha]

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.draw_nonneg
#print axioms RailBridge.Uniform.draw_sum
#print axioms RailBridge.Uniform.draw_off

/-!
# Derivative and continuity of event mass

For a monotone event, the derivative counts the edges that change the result.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

open scoped Classical

private lemma mul_pow_pred {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    (n : ℝ) * x ^ (n - 1) = (n : ℝ) * x ^ n / x := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma hasDerivAt_draw (X : Finset E) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    HasDerivAt (fun t => draw t X)
      (draw q X * (((Fintype.card E - X.card : ℕ) : ℝ) / q - (X.card : ℝ) / (1 - q))) q := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - t) ^ X.card)
      ((X.card : ℝ) * (1 - q) ^ (X.card - 1) * (-1)) q := by
    simpa using ((hasDerivAt_id q).const_sub 1).pow X.card
  have h2 : HasDerivAt (fun t : ℝ => t ^ (Fintype.card E - X.card))
      (((Fintype.card E - X.card : ℕ) : ℝ) * q ^ (Fintype.card E - X.card - 1)) q :=
    hasDerivAt_pow (Fintype.card E - X.card) q
  have hmul := h1.mul h2
  have hq0 : q ≠ 0 := ne_of_gt hq
  have h1q0 : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq')
  convert hmul using 1
  unfold draw
  rw [mul_pow_pred h1q0 X.card, mul_pow_pred hq0 (Fintype.card E - X.card)]
  field_simp
  ring

omit [Fintype V] [DecidableEq V] in
private lemma draw_erase {X : Finset E} {e : E} (he : e ∈ X) {q : ℝ} (hq' : q < 1) :
    draw q X * (q / (1 - q)) = draw q (X.erase e) := by
  have h1q0 : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq')
  have hcard : (X.erase e).card + 1 = X.card := card_erase_add_one he
  have hle : X.card ≤ Fintype.card E := card_le_univ X
  have hrem : Fintype.card E - (X.erase e).card = (Fintype.card E - X.card) + 1 := by omega
  unfold draw
  rw [hrem]
  nth_rw 1 [← hcard]
  rw [pow_succ, pow_succ]
  field_simp
  ring

omit [Fintype V] [DecidableEq V] in
private lemma sum_filter_mem_eq_sum_filter_not_mem (e : E) (f : Finset E → ℝ) :
    ∑ X ∈ univ.filter (fun X : Finset E => e ∈ X), f X =
      ∑ X ∈ univ.filter (fun X : Finset E => e ∉ X), f (insert e X) := by
  refine sum_bij' (fun X _ => X.erase e) (fun Y _ => insert e Y) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    simp [mem_filter]
  · intro Y hY
    simp [mem_filter]
  · intro X hX
    exact insert_erase (mem_filter.mp hX).2
  · intro Y hY
    exact erase_insert (mem_filter.mp hY).2
  · intro X hX
    rw [insert_erase (mem_filter.mp hX).2]

omit [Fintype V] [DecidableEq V] in
theorem mass_deriv (P : Finset E → Prop) (hm : ∀ X Y, X ⊆ Y → P X → P Y)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ a : ℝ, HasDerivAt (fun t => mass (draw t) P) a q ∧
      -q * a = ∑ X : Finset E, draw q X *
        ((univ.filter fun e => ¬ P X ∧ P (insert e X)).card : ℝ) := by
  let d : Finset E → ℝ := fun X =>
    draw q X * (((Fintype.card E - X.card : ℕ) : ℝ) / q - (X.card : ℝ) / (1 - q))
  refine ⟨∑ X : Finset E, if P X then d X else 0, ?_, ?_⟩
  · have hsum :
        HasDerivAt (fun t => ∑ X : Finset E, if P X then draw t X else 0)
          (∑ X : Finset E, if P X then d X else 0) q := by
      refine HasDerivAt.sum fun X _ => ?_
      by_cases hP : P X
      · simpa [hP, d] using hasDerivAt_draw X hq hq'
      · simpa [hP] using hasDerivAt_const q (0 : ℝ)
    simpa [mass] using hsum
  · have hq0 : q ≠ 0 := ne_of_gt hq
    have h1q0 : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq')
    have hmul :
        -q * (∑ X : Finset E, if P X then d X else 0) =
          (∑ X : Finset E, if P X then draw q X * ((X.card : ℝ) * q / (1 - q)) else 0) -
            (∑ X : Finset E, if P X then draw q X * ((Fintype.card E - X.card : ℕ) : ℝ) else 0) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun X _ => ?_
      by_cases hP : P X
      · simp only [hP, ↓reduceIte, d]
        field_simp
        ring
      · simp [hP]
    have hterm1 :
        (∑ X : Finset E, if P X then draw q X * ((X.card : ℝ) * q / (1 - q)) else 0) =
          ∑ e : E, ∑ X ∈ univ.filter (fun X : Finset E => e ∉ X),
            if P (insert e X) then draw q X else 0 := by
      calc
        (∑ X : Finset E, if P X then draw q X * ((X.card : ℝ) * q / (1 - q)) else 0)
            = ∑ X : Finset E, if P X then ∑ e ∈ X, draw q (X.erase e) else 0 := by
              refine sum_congr rfl fun X _ => ?_
              by_cases hP : P X
              · simp only [hP, ↓reduceIte]
                have hinner : ∑ e ∈ X, draw q (X.erase e) = ∑ _e ∈ X, draw q X * (q / (1 - q)) :=
                  sum_congr rfl fun e he => (draw_erase he hq').symm
                rw [hinner, sum_const, nsmul_eq_mul]
                ring
              · simp [hP]
        _ = ∑ X : Finset E, ∑ e : E, if e ∈ X ∧ P X then draw q (X.erase e) else 0 := by
              refine sum_congr rfl fun X _ => ?_
              by_cases hP : P X
              · simp only [hP, ↓reduceIte, and_true, sum_ite_mem, univ_inter]
              · simp [hP]
        _ = ∑ e : E, ∑ X : Finset E, if e ∈ X ∧ P X then draw q (X.erase e) else 0 := sum_comm
        _ = ∑ e : E, ∑ X ∈ univ.filter (fun X : Finset E => e ∈ X),
              if P X then draw q (X.erase e) else 0 := by
              refine sum_congr rfl fun e _ => ?_
              rw [sum_filter]
              refine sum_congr rfl fun X _ => ?_
              by_cases he : e ∈ X <;> simp [he]
        _ = ∑ e : E, ∑ X ∈ univ.filter (fun X : Finset E => e ∉ X),
              if P (insert e X) then draw q X else 0 := by
              refine sum_congr rfl fun e _ => ?_
              rw [sum_filter_mem_eq_sum_filter_not_mem e
                (fun X => if P X then draw q (X.erase e) else 0)]
              refine sum_congr rfl fun X hX => ?_
              rw [erase_insert (mem_filter.mp hX).2]
    have hterm2 :
        (∑ X : Finset E, if P X then draw q X * ((Fintype.card E - X.card : ℕ) : ℝ) else 0) =
          ∑ e : E, ∑ X ∈ univ.filter (fun X : Finset E => e ∉ X),
            if P X then draw q X else 0 := by
      calc
        (∑ X : Finset E, if P X then draw q X * ((Fintype.card E - X.card : ℕ) : ℝ) else 0)
            = ∑ X : Finset E, if P X then ∑ _e ∈ Xᶜ, draw q X else 0 := by
              refine sum_congr rfl fun X _ => ?_
              by_cases hP : P X
              · simp only [hP, ↓reduceIte, sum_const, nsmul_eq_mul, card_compl]
                ring
              · simp [hP]
        _ = ∑ X : Finset E, ∑ e : E, if e ∉ X ∧ P X then draw q X else 0 := by
              refine sum_congr rfl fun X _ => ?_
              by_cases hP : P X
              · simp only [hP, ↓reduceIte, and_true]
                rw [← sum_filter]
                refine sum_congr ?_ fun _ _ => rfl
                ext e
                simp
              · simp [hP]
        _ = ∑ e : E, ∑ X : Finset E, if e ∉ X ∧ P X then draw q X else 0 := sum_comm
        _ = ∑ e : E, ∑ X ∈ univ.filter (fun X : Finset E => e ∉ X),
              if P X then draw q X else 0 := by
              refine sum_congr rfl fun e _ => ?_
              rw [sum_filter]
              refine sum_congr rfl fun X _ => ?_
              by_cases he : e ∉ X <;> simp [he]
    rw [hmul, hterm1, hterm2, ← sum_sub_distrib]
    calc
      ∑ e : E,
          ((∑ X ∈ univ.filter (fun X : Finset E => e ∉ X), if P (insert e X) then draw q X else 0) -
            (∑ X ∈ univ.filter (fun X : Finset E => e ∉ X), if P X then draw q X else 0))
          = ∑ e : E, ∑ X ∈ univ.filter (fun X : Finset E => e ∉ X),
              if ¬ P X ∧ P (insert e X) then draw q X else 0 := by
            refine sum_congr rfl fun e _ => ?_
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun X _ => ?_
            by_cases hPX : P X
            · have hPins : P (insert e X) := hm X (insert e X) (subset_insert e X) hPX
              simp [hPX, hPins]
            · by_cases hPins : P (insert e X) <;> simp [hPX, hPins]
      _ = ∑ e : E, ∑ X : Finset E,
            if ¬ P X ∧ P (insert e X) then draw q X else 0 := by
            refine sum_congr rfl fun e _ => ?_
            rw [sum_filter]
            refine sum_congr rfl fun X _ => ?_
            by_cases he : e ∈ X
            · simp [he, insert_eq_of_mem he]
            · simp [he]
      _ = ∑ X : Finset E, ∑ e : E,
            if ¬ P X ∧ P (insert e X) then draw q X else 0 := sum_comm
      _ = ∑ X : Finset E, draw q X *
            ((univ.filter fun e => ¬ P X ∧ P (insert e X)).card : ℝ) := by
            refine sum_congr rfl fun X _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem mass_continuous (P : Finset E → Prop) : Continuous (fun q => mass (draw q) P) := by
  have hdraw : ∀ X : Finset E, Continuous (fun q => draw q X) := fun X => by
    unfold draw
    rw [← card_compl X]
    exact ((continuous_const.sub continuous_id).pow X.card).mul (continuous_id.pow Xᶜ.card)
  change Continuous (fun q => ∑ X : Finset E, if P X then draw q X else 0)
  refine continuous_finset_sum univ fun X _ => ?_
  by_cases hP : P X
  · simpa [hP] using hdraw X
  · simpa [hP] using continuous_const

#print axioms mass_deriv
#print axioms mass_continuous

end
end RailBridge.Uniform

/-!
# Derivative bound and mass at one

At the next level, `r` or more edges decrease the value of each state.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem mass_decrease {k : ℕ} {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (f : Finset E → ℕ) (hm : ∀ X Y, X ⊆ Y → f Y ≤ f X) (r : ℕ)
    (hr : ∀ X : Finset E, f X = k + 1 →
      r ≤ (univ.filter fun e => f (insert e X) ≤ k).card) :
    ∃ a : ℝ, HasDerivAt (fun t => mass (draw t) (fun X => f X ≤ k)) a q ∧
      (r:ℝ) * (mass (draw q) (fun X => f X ≤ k+1) -
        mass (draw q) (fun X => f X ≤ k)) ≤ -q * a := by
  obtain ⟨a, hderiv, ha⟩ :=
    mass_deriv (fun X => f X ≤ k) (fun X Y hXY hX => le_trans (hm X Y hXY) hX) hq h1
  refine ⟨a, hderiv, ?_⟩
  rw [ha]
  have hdiff :
      mass (draw q) (fun X => f X ≤ k + 1) - mass (draw q) (fun X => f X ≤ k) =
        ∑ X : Finset E, if f X = k + 1 then draw q X else 0 := by
    rw [mass, mass, ← sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases hle : f X ≤ k
    · have hle1 : f X ≤ k + 1 := by omega
      have hne : f X ≠ k + 1 := by omega
      rw [if_pos hle1, if_pos hle, if_neg hne, sub_self]
    · by_cases heq : f X = k + 1
      · have hle1 : f X ≤ k + 1 := by omega
        rw [if_pos hle1, if_neg hle, if_pos heq, sub_zero]
      · have hle1 : ¬ f X ≤ k + 1 := by omega
        rw [if_neg hle1, if_neg hle, if_neg heq, sub_self]
  rw [hdiff, mul_sum]
  refine sum_le_sum fun X _ => ?_
  have hd : 0 ≤ draw q X := draw_nonneg hq.le h1.le X
  by_cases heq : f X = k + 1
  · rw [if_pos heq, mul_comm]
    have hnot : ¬ f X ≤ k := by omega
    refine mul_le_mul_of_nonneg_left ?_ hd
    exact_mod_cast (hr X heq).trans_eq (congrArg card (by ext e; simp [hnot]))
  · rw [if_neg heq, mul_zero]
    exact mul_nonneg hd (Nat.cast_nonneg _)

open scoped Classical in
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mass_at_one (P : Finset E → Prop) :
    mass (draw 1) P = if P ∅ then 1 else 0 := by
  rw [mass, sum_eq_single (∅ : Finset E)]
  · by_cases hP : P ∅ <;> simp [hP, draw]
  · intro X _ hX
    have hne : X.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hX)
    simp [draw, zero_pow hne]
  · intro h
    exact (h (mem_univ _)).elim

#print axioms mass_decrease
#print axioms mass_at_one

end
end RailBridge.Uniform
