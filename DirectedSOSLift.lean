import DirectedSystems
import LayerMean

/-!
Layered cycle moments give directed sum-of-squares points.
-/

namespace DirectedGap

open Finset Localizing SubtourSquares

noncomputable section

private def HasExpansion {L : ℕ} (r : ℕ) (f : Finset (Fin L) → ℝ) : Prop :=
  ∃ terms : List (Finset (Fin L) × ℝ),
    (∀ t ∈ terms, t.1.card ≤ r) ∧
    ∀ S, f S = (terms.map fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0).sum

private theorem HasExpansion.one {L : ℕ} :
    HasExpansion (L := L) 0 (fun _ ↦ 1) := by
  refine ⟨[(∅, 1)], ?_, ?_⟩
  · simp
  · intro S
    simp

private theorem list_expand_mul {L : ℕ} (terms : List (Finset (Fin L) × ℝ))
    (S : Finset (Fin L)) (i : Fin L) (a b : ℝ) :
    (terms.map (fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0)).sum *
        (if i ∈ S then b else a) =
      ((terms.flatMap fun t ↦ [(t.1, t.2 * a), (insert i t.1, t.2 * (b - a))]).map
        (fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0)).sum := by
  induction terms with
  | nil => simp
  | cons t terms ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        add_mul]
      rw [ih]
      by_cases hi : i ∈ S <;> by_cases hA : t.1 ⊆ S
      · have hAi : insert i t.1 ⊆ S := insert_subset hi hA
        simp [hi, hA, hAi]
        ring
      · have hAi : ¬ insert i t.1 ⊆ S := by
          intro h
          exact hA (subset_insert i t.1 |>.trans h)
        simp [hi, hA, hAi]
      · have hAi : ¬ insert i t.1 ⊆ S := by
          intro h
          exact hi (h (mem_insert_self i t.1))
        simp [hi, hA, hAi]
      · have hAi : ¬ insert i t.1 ⊆ S := by
          intro h
          exact hi (h (mem_insert_self i t.1))
        simp [hi, hA, hAi]

private theorem HasExpansion.mul_membership {L r : ℕ} {f : Finset (Fin L) → ℝ}
    (hf : HasExpansion r f) (i : Fin L) (a b : ℝ) :
    HasExpansion (r + 1) (fun S ↦ f S * (if i ∈ S then b else a)) := by
  obtain ⟨terms, hcard, hterms⟩ := hf
  let next := terms.flatMap fun t ↦ [(t.1, t.2 * a), (insert i t.1, t.2 * (b - a))]
  refine ⟨next, ?_, ?_⟩
  · intro t ht
    simp only [next, List.mem_flatMap, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at ht
    obtain ⟨s, hs, rfl | rfl⟩ := ht
    · exact (hcard s hs).trans (Nat.le_add_right _ _)
    · exact (card_insert_le i s.1).trans (Nat.add_le_add_right (hcard s hs) 1)
  · intro S
    change f S * (if i ∈ S then b else a) = _
    rw [hterms S]
    exact list_expand_mul terms S i a b

private theorem pointMoments_expansion {V : Type} [DecidableEq V] {L : ℕ}
    (φ : V → Fin L) (R : Finset (Fin L) → V → V)
    (hbit : ∀ S T v, (φ v ∈ S ↔ φ v ∈ T) → R S v = R T v) (U : Finset (V × V)) :
    HasExpansion U.card (fun S ↦ pointMoments (hit (R S)) U) := by
  induction U using Finset.induction_on with
  | empty => simpa [pointMoments] using (HasExpansion.one (L := L))
  | @insert e U he ih =>
      rw [card_insert_of_not_mem he]
      have h := ih.mul_membership (φ e.1)
        (hit (R ∅) e.1 e.2) (hit (R {φ e.1}) e.1 e.2)
      convert h using 1
      funext S
      rw [pointMoments, prod_insert he]
      by_cases hS : φ e.1 ∈ S
      · simp only [hS,↓reduceIte,hit,pointMoments,hbit S {φ e.1} e.1 (by simp [hS])]
        ring
      · simp only [hS,↓reduceIte,hit,pointMoments,hbit S ∅ e.1 (by simp [hS])]
        ring

private theorem layerMean_sum_fintype {L m : ℕ} {I : Type} [Fintype I]
    (f : I → Finset (Fin L) → ℝ) :
    layerMean L m (fun S ↦ ∑ i, f i S) = ∑ i, layerMean L m (f i) := by
  unfold layerMean
  rw [sum_comm]
  simp_rw [sum_div]

private theorem terms_layer_poly {L r : ℕ} (terms : List (Finset (Fin L) × ℝ))
    (hcard : ∀ t ∈ terms, t.1.card ≤ r) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ m ≤ L,
      p.eval (m : ℝ) = layerMean L m
        (fun S ↦ (terms.map fun t ↦ t.2 * if t.1 ⊆ S then 1 else 0).sum) := by
  induction terms with
  | nil =>
      refine ⟨0, by simp, ?_⟩
      intro m hm
      simp
  | cons t terms ih =>
      have ht : t.1.card ≤ r := hcard t (by simp)
      have htail : ∀ s ∈ terms, s.1.card ≤ r := by
        intro s hs
        exact hcard s (by simp [hs])
      obtain ⟨p, hp, heval⟩ := layer_mean_poly t.1
      obtain ⟨q, hq, hqeval⟩ := ih htail
      refine ⟨t.2 • p + q, (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans (hp.trans ht)) hq), ?_⟩
      intro m hm
      rw [Polynomial.eval_add, Polynomial.eval_smul, heval m hm, hqeval m hm]
      simp only [List.map_cons, List.sum_cons]
      rw [layerMean_sum, layerMean_smul]
      simp [smul_eq_mul]

private theorem expansion_layer_poly {L r : ℕ} {f : Finset (Fin L) → ℝ}
    (hf : HasExpansion r f) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ m ≤ L,
      p.eval (m : ℝ) = layerMean L m f := by
  obtain ⟨terms, hcard, hterms⟩ := hf
  obtain ⟨p, hp, heval⟩ := terms_layer_poly terms hcard
  refine ⟨p, hp, ?_⟩
  intro m hm
  rw [heval m hm]
  congr 1
  funext S
  exact (hterms S).symm

/-- The successor of each vertex depends on one layer bit.
The cut test can use the polynomial for the mean and the full quadratic test. -/
theorem layered_directedSOS {V : Type} [Fintype V] [DecidableEq V] {L d : ℕ} (hd : 1 ≤ d)
    (φ : V → Fin L) (R : Finset (Fin L) → V → V)
    (hR : ∀ S, Function.Bijective (R S)) (hne : ∀ S v, R S v ≠ v)
    (hbit : ∀ S T v, (φ v ∈ S ↔ φ v ∈ T) → R S v = R T v)
    (μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ) (hnorm : μ 1 = 1)
    (hpos : ∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f)
    (hcut : ∀ (x : V → Bool), (∃ u v, x u ≠ x v) →
      ∀ (T : Type) [Fintype T] (A : T → Finset (V × V)) (y : T → ℝ),
      (∀ i, (A i).card ≤ d - 1) →
      let f := fun S => ∑ i : T, y i * pointMoments (hit (R S)) (A i)
      (∃ p : Polynomial ℝ, p.natDegree ≤ d - 1 ∧ ∀ m ≤ L,
        p.eval (m : ℝ) = layerMean L m f) →
      0 ≤ μ (fun S ↦ f S ^ 2 * (outMass x (hit (R S)) - 1))) :
    DirectedSOS d (arcMoment R μ (2 * d)) := by
  have hmoment {U : Finset (V × V)} (hU : U.card ≤ 2*d) :
      arcMoment R μ (2*d) U = μ (fun S ↦ pointMoments (hit (R S)) U) := if_pos hU
  have hins {U : Finset (V × V)} (hU : U.card < 2*d) (u v : V) :
      arcMoment R μ (2*d) (insert (u,v) U) =
      μ (fun S ↦ pointMoments (hit (R S)) U * hit (R S) u v) := by
    rw [hmoment ((card_insert_le _ _).trans hU)]
    apply congr_arg μ
    funext S
    rw [hit_insert,mul_comm]
  have hquad (T : Type) [Fintype T] (A : T → Finset (V × V)) (y : T → ℝ)
      (g : Finset (Fin L) → ℝ) :
      (∑ i, ∑ j, y i * y j *
          μ (fun S ↦ pointMoments (hit (R S)) (A i ∪ A j) * g S)) =
        μ (fun S ↦ (∑ i, y i * pointMoments (hit (R S)) (A i)) ^ 2 * g S) := by
    calc
      _ = μ (∑ i, ∑ j, (y i * y j) •
          (fun S ↦ pointMoments (hit (R S)) (A i ∪ A j) * g S)) := by
            simp only [map_sum,LinearMapClass.map_smul,smul_eq_mul]
      _ = _ := by
        apply congr_arg μ
        funext S
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hit_union,sq,sum_mul,mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hpsd : PSD d (arcMoment R μ (2*d)) := by
    intro T _ A y hA
    have hcard (i j : T) : (A i ∪ A j).card ≤ 2*d :=
      (card_union_le _ _).trans ((Nat.add_le_add (hA i) (hA j)).trans (by omega))
    simp_rw [hmoment (hcard _ _)]
    have h := hquad T A y (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    exact hpos _ fun _ => sq_nonneg _
  have hstep : PSD (d-1+1) (arcMoment R μ (2*d)) := by rwa [Nat.sub_add_cancel hd]
  refine ⟨?_,?_,hpsd,psd_insert hstep,psd_sub_insert hstep,?_,?_⟩
  · rw [hmoment (by simp)]
    simpa [pointMoments,show (1 : Finset (Fin L) → ℝ) = fun _ => (1:ℝ) from rfl] using hnorm
  · intro U hU
    exact if_neg (by omega)
  · intro U hU u
    have hh : U.card < 2*d := by omega
    simp_rw [hins hh,← map_sum,hmoment hh.le]
    refine ⟨?_,?_,?_⟩
    · simp [hit,hne,show (fun _ : Finset (Fin L) => (0:ℝ)) = 0 from rfl]
    · apply congr_arg μ
      funext S
      simp only [Finset.sum_apply,← mul_sum,hit_out,mul_one]
    · apply congr_arg μ
      funext S
      simp only [Finset.sum_apply,← mul_sum,hit_in _ (hR S),mul_one]
  · intro x hx T _ A y hA
    have hcard (i j : T) : (A i ∪ A j).card < 2*d :=
      (card_union_le _ _).trans_lt ((Nat.add_le_add (hA i) (hA j)).trans_lt (by omega))
    have heq (i j : T) :
        outMass x (fun u v => arcMoment R μ (2*d) (insert (u,v) (A i ∪ A j))) -
          arcMoment R μ (2*d) (A i ∪ A j) =
        μ (fun S => pointMoments (hit (R S)) (A i ∪ A j) *
          (outMass x (hit (R S)) - 1)) := by
      simp_rw [hins (hcard i j)]
      rw [outMass_linear,hmoment (hcard i j).le,← μ.map_sub]
      apply congr_arg μ
      funext S
      simp only [Pi.sub_apply,mul_sub,mul_one]
    simp_rw [heq]
    rw [hquad T A y (fun S => outMass x (hit (R S)) - 1)]
    apply hcut x hx T A y hA
    choose p hp heval using fun i : T ↦ expansion_layer_poly
      (pointMoments_expansion φ R hbit (A i))
    let q : Polynomial ℝ := ∑ i : T, y i • p i
    refine ⟨q,?_,?_⟩
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _
        (fun i _ ↦ (Polynomial.natDegree_smul_le _ _).trans ((hp i).trans (hA i)))
    · intro m hm
      change (Polynomial.evalRingHom (m : ℝ)) (∑ i : T, y i • p i) = _
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
      simp_rw [heval _ m hm]
      rw [layerMean_sum_fintype (fun i S => y i * pointMoments (hit (R S)) (A i))]
      exact sum_congr rfl fun i _ => (layerMean_smul _ _ _ _).symm

#print axioms layered_directedSOS

end

end DirectedGap
