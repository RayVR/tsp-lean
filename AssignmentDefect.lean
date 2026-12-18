import TripleCovers

/-!
# Defects in regular assignments

A regular assignment matrix is a sum of supported permutations.
-/

namespace FractionalCuts

open Finset

noncomputable section

/-- A regular matrix on the allowed incidences has the same cost bound for each layer. -/
theorem regular_assignment_cost
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (T : I → Finset V) (w : I → V → ℤ) (a : I → V → ℕ) (d : ℕ) (hd : 0 < d)
    (hrow : ∀ i, ∑ v, a i v = d)
    (hcol : ∀ v, ∑ i, a i v = d)
    (hsupport : ∀ i v, 0 < a i v → v ∈ T i)
    (M : ℤ)
    (hmatch : ∀ h : I ≃ V, (∀ i, h i ∈ T i) → ∑ i, w i (h i) ≤ M) :
    ∑ i, ∑ v, (a i v : ℤ) * w i v ≤ d * M := by
  have hc : Fintype.card I * d = Fintype.card V * d := by
    calc
      _ = ∑ i, ∑ v, a i v := by simp [hrow]
      _ = ∑ v, ∑ i, a i v := sum_comm
      _ = _ := by simp [hcol]
  let e : I ≃ V := Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_right hd hc)
  obtain ⟨p,hp⟩ := permutation_layers d (fun i j => a i (e j))
    (fun i => (e.sum_comp (a i)).trans (hrow i)) (fun j => hcol (e j))
  have hallowed (s : Fin d) (i : I) : e (p s i) ∈ T i := by
    apply hsupport
    rw [← hp]
    have h := single_le_sum (s := univ)
      (f := fun t => if p t i = p s i then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ s)
    simpa using h
  have hvalue (i : I) : (∑ v, (a i v : ℤ) * w i v) =
      ∑ s, w i (e (p s i)) := by
    rw [← e.sum_comp (fun v => (a i v : ℤ) * w i v)]
    simp_rw [← hp, Nat.cast_sum,sum_mul]
    rw [sum_comm]
    simp
  simp_rw [hvalue]
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) (fun s _ => hmatch ((p s).trans e) (hallowed s))

/-- A three-regular incidence system satisfies the matching cost bound three times. -/
theorem regular_triple_cost
    {V I : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I]
    (T : I → Finset V) (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (univ.filter fun i => v ∈ T i).card = 3)
    (w : I → V → ℤ) (M : ℤ)
    (hmatch : ∀ h : I ≃ V,
      (∀ i, h i ∈ T i) → ∑ i, w i (h i) ≤ M) :
    (∑ i, ∑ v ∈ T i, w i v) ≤ 3 * M := by
  let a : I → V → ℕ := fun i v => if v ∈ T i then 1 else 0
  have hrow : ∀ i, ∑ v, a i v = 3 := by
    intro i
    simp [a, hthree i]
  have hcol : ∀ v, ∑ i, a i v = 3 := by
    intro v
    simp [a, ← hdegree v]
  have hs : ∀ i v, 0 < a i v → v ∈ T i := by
    intro i v hv
    by_contra hn
    simp [a, hn] at hv
  have h := regular_assignment_cost T w a 3 (by decide) hrow hcol hs M hmatch
  simpa [a] using h

/-- With a deficit of one unit, some incidence occurs in no maximum assignment. -/
theorem assignment_defect
    {V I : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I]
    (T : I → Finset V)
    (hthree : ∀ i, (T i).card = 3)
    (hdegree : ∀ v, (univ.filter fun i => v ∈ T i).card = 3)
    (w : I → V → ℤ) (M : ℤ)
    (htotal : ∑ i, ∑ v ∈ T i, w i v = 3 * M - 1)
    (hmatch : ∀ h : I ≃ V,
      (∀ i, h i ∈ T i) → ∑ i, w i (h i) ≤ M) :
    ∃ i, ∃ v ∈ T i, ∀ h : I ≃ V,
      (∀ j, h j ∈ T j) → h i = v →
        ∑ j, w j (h j) ≤ M - 1 := by
  classical
  by_contra hdefect
  push_neg at hdefect
  let E := Σ i : I, {v // v ∈ T i}
  have hcover (e : E) : ∃ h : I ≃ V,
      (∀ j, h j ∈ T j) ∧ h e.1 = e.2.1 ∧ M - 1 < ∑ j, w j (h j) := by
    obtain ⟨h, ha, hf, hc⟩ := hdefect e.1 e.2.1 e.2.2
    exact ⟨h, ha, hf, hc⟩
  let H : E → (I ≃ V) := fun e => Classical.choose (hcover e)
  have Hallowed (e : E) : ∀ j, H e j ∈ T j :=
    (Classical.choose_spec (hcover e)).1
  have Hfixed (e : E) : H e e.1 = e.2.1 :=
    (Classical.choose_spec (hcover e)).2.1
  have Hcost (e : E) : ∑ j, w j (H e j) = M := by
    have hlo := (Classical.choose_spec (hcover e)).2.2
    change M - 1 < ∑ j, w j (H e j) at hlo
    have hhi := hmatch (H e) (Hallowed e)
    omega
  let A : I → V → ℕ := fun i v =>
    ∑ e : E, if H e i = v then 1 else 0
  have hArow : ∀ i, ∑ v, A i v = Fintype.card E := by
    intro i
    unfold A
    rw [sum_comm]
    simp
  have hAcol : ∀ v, ∑ i, A i v = Fintype.card E := by
    intro v
    unfold A
    rw [sum_comm]
    calc
      _ = ∑ e : E, 1 := by
        apply sum_congr rfl
        intro e _
        rw [Fintype.sum_equiv (H e)
          (fun i => if H e i = v then 1 else 0)
          (fun u => if u = v then 1 else 0) (fun _ => rfl)]
        simp
      _ = _ := by simp
  have hAsupport : ∀ i v, 0 < A i v → v ∈ T i := by
    intro i v hav
    by_contra hv
    have hne (e : E) : H e i ≠ v := fun he => hv (he ▸ Hallowed e i)
    unfold A at hav
    simp [hne] at hav
  have hApositive (i : I) (v : V) (hv : v ∈ T i) : 0 < A i v := by
    let e : E := ⟨i, ⟨v, hv⟩⟩
    unfold A
    have hs := single_le_sum
      (f := fun z : E => if H z i = v then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ e)
    have he : H e i = v := Hfixed e
    simp [he] at hs ⊢
    exact hs
  have hEcard : Fintype.card E = 3 * Fintype.card I := by
    calc
      Fintype.card E = ∑ i, Fintype.card {v // v ∈ T i} := Fintype.card_sigma
      _ = ∑ i, (T i).card := by
        apply sum_congr rfl
        intro i _
        exact Fintype.card_coe (T i)
      _ = _ := by simp [hthree, mul_comm]
  let R : I → V → ℕ := fun i v => A i v - if v ∈ T i then 1 else 0
  have hpoint (i : I) (v : V) :
      A i v = R i v + if v ∈ T i then 1 else 0 := by
    by_cases hv : v ∈ T i
    · simp [R, hv]
      have := hApositive i v hv
      omega
    · simp [R, hv]
  have hRrow : ∀ i, ∑ v, R i v = Fintype.card E - 3 := by
    intro i
    have hs := hArow i
    have heq : (∑ v, A i v) = (∑ v, R i v) + 3 := by
      calc
        _ = ∑ v, (R i v + if v ∈ T i then 1 else 0) := by
          apply sum_congr rfl
          intro v _
          exact hpoint i v
        _ = (∑ v, R i v) + ∑ v, (if v ∈ T i then 1 else 0) :=
          sum_add_distrib
        _ = _ := by simp [hthree i]
    rw [heq] at hs
    omega
  have hRcol : ∀ v, ∑ i, R i v = Fintype.card E - 3 := by
    intro v
    have hs := hAcol v
    have heq : (∑ i, A i v) = (∑ i, R i v) + 3 := by
      calc
        _ = ∑ i, (R i v + if v ∈ T i then 1 else 0) := by
          apply sum_congr rfl
          intro i _
          exact hpoint i v
        _ = (∑ i, R i v) + ∑ i, (if v ∈ T i then 1 else 0) :=
          sum_add_distrib
        _ = _ := by simp [← hdegree v]
    rw [heq] at hs
    omega
  have hRsupport : ∀ i v, 0 < R i v → v ∈ T i := by
    intro i v hv
    exact hAsupport i v (by rw [hpoint]; omega)
  have hAcost :
      (∑ i, ∑ v, (A i v : ℤ) * w i v) = (Fintype.card E : ℤ) * M := by
    calc
      _ = ∑ i, ∑ v, ∑ e : E,
          (if H e i = v then w i v else 0) := by
        unfold A
        push_cast
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro v _
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro e _
        by_cases he : H e i = v <;> simp [he]
      _ = ∑ e : E, ∑ i, ∑ v,
          (if H e i = v then w i v else 0) := by
        calc
          _ = ∑ i, ∑ e : E, ∑ v,
              (if H e i = v then w i v else 0) := by
            apply sum_congr rfl
            intro i _
            rw [sum_comm]
          _ = _ := by rw [sum_comm]
      _ = ∑ e : E, ∑ i, w i (H e i) := by
        apply sum_congr rfl
        intro e _
        apply sum_congr rfl
        intro i _
        simp
      _ = ∑ _e : E, M := by
        apply sum_congr rfl
        intro e _
        exact Hcost e
      _ = _ := by simp
  have hsplit :
      (∑ i, ∑ v, (A i v : ℤ) * w i v) =
        (∑ i, ∑ v ∈ T i, w i v) +
          ∑ i, ∑ v, (R i v : ℤ) * w i v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show (∑ v ∈ T i, w i v) =
        ∑ v, if v ∈ T i then w i v else 0 by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [hpoint]
    push_cast
    by_cases hv : v ∈ T i
    · simp [hv]
      ring
    · simp [hv]
  have hRcostEq :
      (∑ i, ∑ v, (R i v : ℤ) * w i v) =
        (Fintype.card E - 3 : ℕ) * M + 1 := by
    rw [hAcost] at hsplit
    rw [htotal] at hsplit
    have hIpos : 0 < Fintype.card I := by
      by_contra hn
      have hIzero : Fintype.card I = 0 := by omega
      have hempty : IsEmpty I := Fintype.card_eq_zero_iff.mp hIzero
      have hsumzero : (∑ i, ∑ v ∈ T i, w i v) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact (hempty.false i).elim
      rw [hsumzero] at htotal
      omega
    have hthreeE : 3 ≤ Fintype.card E := by rw [hEcard]; omega
    have hcast : ((Fintype.card E - 3 : ℕ) : ℤ) =
        (Fintype.card E : ℤ) - 3 := by omega
    rw [hcast]
    calc
      _ = (Fintype.card E : ℤ) * M - (3 * M - 1) := by linarith [hsplit]
      _ = ((Fintype.card E : ℤ) - 3) * M + 1 := by ring
  by_cases hd : Fintype.card E - 3 = 0
  · have hRzero (i : I) (v : V) : R i v = 0 := by
      have hle := single_le_sum (f := R i) (fun _ _ => Nat.zero_le _) (mem_univ v)
      rw [hRrow i, hd] at hle
      omega
    simp [hRzero, hd] at hRcostEq
  · have hRbound := regular_assignment_cost T w R (Fintype.card E - 3)
      (Nat.pos_of_ne_zero hd) hRrow hRcol hRsupport M hmatch
    rw [hRcostEq] at hRbound
    omega

#print axioms regular_assignment_cost
#print axioms regular_triple_cost
#print axioms assignment_defect

end

end FractionalCuts
