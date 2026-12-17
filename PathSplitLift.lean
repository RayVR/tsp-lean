import PathSplitSquares

/-!
Finite assignment models give standard unordered sum-of-squares witnesses.
-/

namespace PathSplitLift

open Finset PathSplitSquares

noncomputable section

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [LinearOrder V]

/-- The unordered edge indicator induced by directed indicators. -/
def edgeValue (x : V → V → Ω → ℝ) (e : StandardSA.Edge V) : Ω → ℝ :=
  x e.1.1 e.1.2 + x e.1.2 e.1.1

/-- The square-free monomial for a set of unordered edges. -/
def monomial (x : V → V → Ω → ℝ) (S : Finset (StandardSA.Edge V)) : Ω → ℝ :=
  ∏ e ∈ S, edgeValue x e

/-- Truncate assignment moments at the standard order bound. -/
def moments (t : ℕ) (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (x : V → V → Ω → ℝ) (S : Finset (StandardSA.Edge V)) : ℝ :=
  if S.card ≤ 2 * t then mu (monomial x S) else 0

omit [Fintype Ω] in
private theorem prod_union_idem {E : Type*} [DecidableEq E]
    (f : E → Ω → ℝ) (hidem : ∀ e, f e * f e = f e) (S T : Finset E) :
    (∏ e ∈ S ∪ T, f e) = (∏ e ∈ S, f e) * ∏ e ∈ T, f e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
      by_cases het : e ∈ T
      · have hu : insert e S ∪ T = S ∪ T := by ext z; simp [het]
        have heU : e ∈ S ∪ T := mem_union_right S het
        have hfix : f e * (∏ z ∈ S ∪ T, f z) = ∏ z ∈ S ∪ T, f z := by
          calc
            f e * (∏ z ∈ S ∪ T, f z) =
                f e * (f e * ∏ z ∈ (S ∪ T).erase e, f z) := by
                  rw [mul_prod_erase (S ∪ T) f heU]
            _ = f e * ∏ z ∈ (S ∪ T).erase e, f z := by
                  rw [← mul_assoc, hidem]
            _ = ∏ z ∈ S ∪ T, f z := mul_prod_erase (S ∪ T) f heU
        rw [hu, prod_insert he]
        calc
          (∏ z ∈ S ∪ T, f z) = f e * (∏ z ∈ S ∪ T, f z) := hfix.symm
          _ = f e * ((∏ z ∈ S, f z) * ∏ z ∈ T, f z) := by rw [← ih]
          _ = (f e * ∏ z ∈ S, f z) * ∏ z ∈ T, f z := by rw [mul_assoc]
      · have heU : e ∉ S ∪ T := by simp [he, het]
        rw [insert_union, prod_insert heU, prod_insert he, ih]
        ring

omit [Fintype Ω] [Fintype V] in
private theorem monomial_union (x : V → V → Ω → ℝ)
    (hbool : ∀ e, edgeValue x e * edgeValue x e = edgeValue x e) (S T : Finset (StandardSA.Edge V)) :
    monomial x (S ∪ T) = monomial x S * monomial x T :=
  prod_union_idem (edgeValue x) hbool S T

omit [Fintype Ω] [Fintype V] in
private theorem monomial_insert (x : V → V → Ω → ℝ)
    (hbool : ∀ e, edgeValue x e * edgeValue x e = edgeValue x e)
    (e : StandardSA.Edge V) (S : Finset (StandardSA.Edge V)) :
    monomial x (insert e S) = monomial x S * edgeValue x e := by
  rw [show insert e S = S ∪ {e} by ext z; simp [or_comm], monomial_union x hbool]
  simp [monomial]

omit [Fintype Ω] [Fintype V] in
private theorem monomial_mem (degree : DegreeSystem Ω) (q : ℕ)
    (x : V → V → Ω → ℝ)
    (hedge : ∀ e, edgeValue x e ∈ degree.space q)
    (S : Finset (StandardSA.Edge V)) :
    monomial x S ∈ degree.space (q * S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa [monomial] using degree.const_mem 1
  | @insert e S he ih =>
      rw [monomial, prod_insert he, card_insert_of_not_mem he, Nat.mul_add]
      simpa [Nat.mul_one, mul_comm] using degree.mul_mem ih (hedge e)

omit [Fintype Ω] [Fintype V] in
private theorem moment_eq {t : ℕ} {mu : (Ω → ℝ) →ₗ[ℝ] ℝ}
    {x : V → V → Ω → ℝ} {S : Finset (StandardSA.Edge V)}
    (hS : S.card ≤ 2 * t) :
    moments t mu x S = mu (monomial x S) := if_pos hS

omit [Fintype Ω] [Fintype V] in
private theorem quadratic_identity
    (mu : (Ω → ℝ) →ₗ[ℝ] ℝ) (x : V → V → Ω → ℝ)
    (hbool : ∀ e, edgeValue x e * edgeValue x e = edgeValue x e)
    {I : Type*} [Fintype I] (S : I → Finset (StandardSA.Edge V)) (c : I → ℝ)
    (g : Ω → ℝ) :
    (∑ i : I, ∑ j : I, c i * c j * mu (monomial x (S i ∪ S j) * g)) =
      mu ((∑ i : I, c i • monomial x (S i)) ^ 2 * g) := by
  calc
    _ = mu (∑ i : I, ∑ j : I,
        (c i * c j) • (monomial x (S i ∪ S j) * g)) := by
      simp only [map_sum, LinearMapClass.map_smul, smul_eq_mul]
    _ = _ := by
      apply congrArg mu
      funext ω
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, Pi.mul_apply,
        monomial_union x hbool, sum_mul, mul_sum]
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

omit [Fintype Ω] [Fintype V] in
private theorem combination_mem (degree : DegreeSystem Ω) (q d : ℕ)
    (x : V → V → Ω → ℝ)
    (hedge : ∀ e, edgeValue x e ∈ degree.space q)
    {I : Type*} [Fintype I] (S : I → Finset (StandardSA.Edge V)) (c : I → ℝ)
    (hS : ∀ i, (S i).card ≤ d) :
    (∑ i : I, c i • monomial x (S i)) ∈ degree.space (q * d) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact degree.mono (Nat.mul_le_mul_left q (hS i)) (monomial_mem degree q x hedge (S i))

omit [Fintype Ω] in
private theorem residual_eq {t : ℕ} {mu : (Ω → ℝ) →ₗ[ℝ] ℝ}
    {x : V → V → Ω → ℝ}
    (hbool : ∀ e, edgeValue x e * edgeValue x e = edgeValue x e)
    (color : V → Bool) {S : Finset (StandardSA.Edge V)} (hS : S.card < 2 * t) :
    StandardSOS.subtourResidual (moments t mu x) color S =
      mu (monomial x S * (unorderedCut color x - 2)) := by
  unfold StandardSOS.subtourResidual Localizing.linearResidual
  rw [moment_eq hS.le]
  have hins (e : StandardSA.Edge V) :
      moments t mu x (insert e S) = mu (monomial x S * edgeValue x e) := by
    rw [moment_eq ((card_insert_le e S).trans hS), monomial_insert x hbool]
  simp_rw [hins, one_mul, ← map_sum]
  calc
    -2 * mu (monomial x S) + mu (∑ e ∈ StandardSOS.cutEdges color,
        monomial x S * edgeValue x e) =
        mu ((-2 : ℝ) • monomial x S) +
          mu (∑ e ∈ StandardSOS.cutEdges color, monomial x S * edgeValue x e) := by
            rw [map_smul]
            rfl
    _ = mu ((-2 : ℝ) • monomial x S +
          ∑ e ∈ StandardSOS.cutEdges color, monomial x S * edgeValue x e) := by
            rw [map_add]
    _ = _ := by
      apply congrArg mu
      funext ω
      unfold unorderedCut
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply, Finset.sum_apply, edgeValue,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum]
      ring

omit [Fintype Ω] in
private theorem mul_idem_square {f g : Ω → ℝ} (hg : g * g = g) :
    f ^ 2 * g = (f * g) ^ 2 := by
  funext ω
  have hpoint := congr_fun hg ω
  simp only [Pi.mul_apply, Pi.pow_apply] at hpoint ⊢
  nlinarith

omit [Fintype Ω] in
/-- Local Boolean paths give a standard unordered SOS witness. -/
theorem feasible (t q : ℕ) (ht : 1 ≤ t)
    (degree : DegreeSystem Ω) (mu : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hnorm : mu 1 = 1)
    (hpositive : ∀ z ∈ degree.space (q * t), 0 ≤ mu (z ^ 2))
    (x : V → V → Ω → ℝ)
    (hx : ∀ u v, x u v ∈ degree.space q)
    (hbool : ∀ e, edgeValue x e * edgeValue x e = edgeValue x e)
    (hdegree : ∀ i, ∑ e ∈ StandardSOS.incidentEdges i, edgeValue x e = fun _ => 2)
    (hsplit : ∀ color : V → Bool, (∃ a b, color a ≠ color b) →
      ∃ a b p,
        color a = true ∧ color b = false ∧
        (∀ u v, p u v ∈ degree.space q) ∧
        (∀ u v, p u v * p u v = p u v) ∧
        (∀ u v, (x u v - p u v) * (x u v - p u v) = x u v - p u v) ∧
        (∀ ω u, divergence p u ω = if u = a then 1 else if u = b then -1 else 0) ∧
        ∀ ω u, divergence (fun u v => x u v - p u v) u ω =
          if u = a then -1 else if u = b then 1 else 0) :
    StandardSOS.Feasible t (moments t mu x) := by
  have hedge : ∀ e, edgeValue x e ∈ degree.space q := by
    intro e
    exact (degree.space q).add_mem (hx e.1.1 e.1.2) (hx e.1.2 e.1.1)
  have hqt : q * (t - 1) + q = q * t := by
    calc
      q * (t - 1) + q = q * (t - 1) + q * 1 := by simp
      _ = q * ((t - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = q * t := by rw [Nat.sub_add_cancel ht]
  have hpsd : Localizing.PSD t (moments t mu x) := by
    intro I _ S c hS
    have hcard (i j : I) : (S i ∪ S j).card ≤ 2 * t :=
      (card_union_le _ _).trans ((Nat.add_le_add (hS i) (hS j)).trans (by omega))
    simp_rw [moment_eq (hcard _ _)]
    rw [show (∑ i : I, ∑ j : I, c i * c j * mu (monomial x (S i ∪ S j))) =
        mu ((∑ i : I, c i • monomial x (S i)) ^ 2) by
      simpa only [mul_one] using quadratic_identity mu x hbool S c (1 : Ω → ℝ)]
    exact hpositive _ (combination_mem degree q t x hedge S c hS)
  refine {
    normalized := by
      rw [moment_eq (by simp), monomial]
      simpa using hnorm
    truncated := fun S hS => if_neg (not_le.mpr hS)
    psd := hpsd
    lower_box_psd := ?_
    upper_box_psd := ?_
    subtour_psd := ?_
    degree := ?_
  }
  · intro e I _ S c hS
    have hcard (i j : I) : (insert e (S i ∪ S j)).card ≤ 2 * t := by
      calc
        _ ≤ (S i ∪ S j).card + 1 := card_insert_le _ _
        _ ≤ (S i).card + (S j).card + 1 := Nat.add_le_add_right (card_union_le _ _) 1
        _ ≤ (t - 1) + (t - 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (hS i) (hS j)) 1
        _ ≤ 2 * t := by omega
    simp_rw [moment_eq (hcard _ _), monomial_insert x hbool]
    rw [quadratic_identity mu x hbool S c (edgeValue x e)]
    rw [show (∑ i : I, c i • monomial x (S i)) ^ 2 * edgeValue x e =
        ((∑ i : I, c i • monomial x (S i)) * edgeValue x e) ^ 2 by
      exact mul_idem_square (hbool e)]
    apply hpositive
    rw [← hqt]
    exact degree.mul_mem (combination_mem degree q (t - 1) x hedge S c hS) (hedge e)
  · intro e I _ S c hS
    have hcard (i j : I) : (insert e (S i ∪ S j)).card ≤ 2 * t := by
      calc
        _ ≤ (S i ∪ S j).card + 1 := card_insert_le _ _
        _ ≤ (S i).card + (S j).card + 1 := Nat.add_le_add_right (card_union_le _ _) 1
        _ ≤ (t - 1) + (t - 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (hS i) (hS j)) 1
        _ ≤ 2 * t := by omega
    have hbase (i j : I) : (S i ∪ S j).card ≤ 2 * t :=
      (card_union_le _ _).trans ((Nat.add_le_add (hS i) (hS j)).trans (by omega))
    simp_rw [moment_eq (hbase _ _), moment_eq (hcard _ _), monomial_insert x hbool]
    have hcomp : (1 - edgeValue x e) * (1 - edgeValue x e) = 1 - edgeValue x e := by
      funext ω
      have he := congr_fun (hbool e) ω
      simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply] at he ⊢
      nlinarith
    rw [show (∑ i : I, ∑ j : I, c i * c j *
        (mu (monomial x (S i ∪ S j)) - mu (monomial x (S i ∪ S j) * edgeValue x e))) =
        ∑ i : I, ∑ j : I, c i * c j *
          mu (monomial x (S i ∪ S j) * (1 - edgeValue x e)) by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← map_sub]
      congr 2
      funext ω
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
      ring]
    rw [quadratic_identity mu x hbool S c (1 - edgeValue x e)]
    rw [show (∑ i : I, c i • monomial x (S i)) ^ 2 * (1 - edgeValue x e) =
        ((∑ i : I, c i • monomial x (S i)) * (1 - edgeValue x e)) ^ 2 by
      exact mul_idem_square hcomp]
    apply hpositive
    rw [← hqt]
    apply degree.mul_mem (combination_mem degree q (t - 1) x hedge S c hS)
    exact (degree.space q).sub_mem
      (degree.mono (Nat.zero_le q) (degree.const_mem 1)) (hedge e)
  · intro color hcolor I _ S c hS
    obtain ⟨a, b, p, ha, hb, hp, hpBool, hqBool, hdivP, hdivQ⟩ := hsplit color hcolor
    have hcard (i j : I) : (S i ∪ S j).card < 2 * t :=
      (card_union_le _ _).trans_lt ((Nat.add_le_add (hS i) (hS j)).trans_lt (by omega))
    simp_rw [residual_eq hbool color (hcard _ _)]
    rw [quadratic_identity mu x hbool S c (unorderedCut color x - 2)]
    exact cut_slack_square_nonneg degree mu (q * (t - 1)) q
      (by rw [hqt]; exact hpositive) color a b ha hb x p hx hp hpBool hqBool
      hdivP hdivQ (∑ i : I, c i • monomial x (S i))
      (combination_mem degree q (t - 1) x hedge S c hS)
  · intro S hS i
    have hbase : S.card ≤ 2 * t := by omega
    have hins (e : StandardSA.Edge V) :
        moments t mu x (insert e S) = mu (monomial x S * edgeValue x e) := by
      rw [moment_eq ((card_insert_le e S).trans (by omega)), monomial_insert x hbool]
    simp_rw [hins, ← map_sum]
    rw [← Finset.mul_sum, hdegree i]
    rw [show monomial x S * (fun _ => (2 : ℝ)) = (2 : ℝ) • monomial x S by
      ext ω
      simp [smul_eq_mul, mul_comm]]
    rw [map_smul, moment_eq hbase]
    simp only [smul_eq_mul]

omit [Fintype Ω] in
/-- The standard edge objective is the expected cost of all edges in the tour. -/
theorem objective_moments (t : ℕ) (ht : 1 ≤ t)
    (mu : (Ω → ℝ) →ₗ[ℝ] ℝ) (x : V → V → Ω → ℝ)
    (c : V → V → ℝ) :
    (∑ e : StandardSA.Edge V, c e.1.1 e.1.2 * moments t mu x {e}) =
      mu (fun ω => ∑ e : StandardSA.Edge V,
        c e.1.1 e.1.2 * (x e.1.1 e.1.2 ω + x e.1.2 e.1.1 ω)) := by
  have hsingle (e : StandardSA.Edge V) :
      moments t mu x {e} = mu (monomial x {e}) := moment_eq (by simp; omega)
  simp_rw [hsingle]
  calc
    (∑ e : StandardSA.Edge V, c e.1.1 e.1.2 * mu (monomial x {e})) =
        ∑ e : StandardSA.Edge V, mu (c e.1.1 e.1.2 • monomial x {e}) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [map_smul]
          rfl
    _ = mu (∑ e : StandardSA.Edge V, c e.1.1 e.1.2 • monomial x {e}) := by rw [map_sum]
    _ = _ := by
      apply congrArg mu
      funext ω
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial, prod_singleton,
        edgeValue, Pi.add_apply]

#print axioms feasible
#print axioms objective_moments

end

end PathSplitLift
