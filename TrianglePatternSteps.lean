import TrianglePatternPorts
import RailMultiplicity

/-!
# Step counts from a triangle pattern

If the base count is zero, the first step has count zero. Each other step has count two.
-/

namespace RailBridge.Subdivision

open Finset RailBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Equiv.Perm (I × Bool)} {D F : Finset I} {A : Finset (I × Bool)}
  {n : ℕ}

/-- The count on one step of a uniform rail. -/
noncomputable def patternStep (n : ℕ) (D : Finset I)
    (A : Finset (I × Bool)) (F : Finset I)
    (e : RailEdge (rails n : I → List (City I n))) : ℕ :=
  if patternBase D A F e.1 = 0 then if e.2.val = 0 then 0 else 2
  else patternBase D A F e.1

omit [Fintype I] in
/-- The step count has the parity of its base count. -/
theorem patternStep_parity (e : RailEdge (rails n : I → List (City I n))) :
    (patternStep n D A F e : ZMod 2) = (patternBase D A F e.1 : ZMod 2) := by
  have htwo : ((2 : ℕ) : ZMod 2) = 0 := by decide
  by_cases h : patternBase D A F e.1 = 0
  · rw [patternStep]
    simp only [h, if_pos, Nat.cast_ite, Nat.cast_zero, Nat.cast_ofNat]
    split
    · rfl
    · exact htwo
  · simp [patternStep, h]

omit [Fintype I] in
/-- A positive base count gives a positive count on each step. -/
theorem patternStep_pos (e : RailEdge (rails n : I → List (City I n)))
    (h : 0 < patternBase D A F e.1) : 0 < patternStep n D A F e := by
  rw [patternStep]
  simp [h.ne', h]

omit [Fintype I] in
/-- One rail has at most one omitted step. -/
theorem patternStep_unique_zero
    (e f : RailEdge (rails n : I → List (City I n))) (hef : e.1 = f.1)
    (he : patternStep n D A F e = 0) (hf : patternStep n D A F f = 0) : e = f := by
  have he0 : e.2.val = 0 := by
    unfold patternStep at he
    split at he
    next => split at he <;> omega
    next => omega
  have hf0 : f.2.val = 0 := by
    unfold patternStep at hf
    split at hf
    next => split at hf <;> omega
    next => omega
  rcases e with ⟨i, e⟩
  rcases f with ⟨j, f⟩
  change i = j at hef
  subst j
  have hst : e = f := Fin.ext (he0.trans hf0.symm)
  subst f
  rfl

private theorem step_sum_zero (hn : 0 < n) :
    (∑ s : Fin n, if s.val = 0 then 0 else 2) = 2 * (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_succ]
  simp [Nat.mul_comm]

omit [Fintype I] in
private theorem rail_step_sum (hn : 0 < n) (i : I) :
    (∑ s : Fin ((rails n i).length - 1),
      patternStep n D A F ⟨i, s⟩) =
      if patternBase D A F i = 0 then 2 * (n - 1)
      else n * patternBase D A F i := by
  let e : Fin ((rails n i).length - 1) ≃ Fin n :=
    finCongr (by rw [rails_length, Nat.add_sub_cancel])
  rw [show (∑ s : Fin ((rails n i).length - 1), patternStep n D A F ⟨i, s⟩) =
      ∑ s : Fin n, patternStep n D A F ⟨i, e.symm s⟩ by
    exact e.sum_comp (fun s => patternStep n D A F ⟨i, e.symm s⟩)]
  by_cases h : patternBase D A F i = 0
  · simp only [patternStep, h, ↓reduceIte]
    simpa [e, finCongr] using step_sum_zero hn
  simp [patternStep, h]

private def inactiveCount (A : Finset (I × Bool)) : ℕ :=
  (univ.filter fun p : I × Bool => p ∉ A).card

private theorem inactive_count (h : TrianglePattern R D A F) :
    (∑ i, if (i, false) ∉ A ∨ (i, true) ∉ A then 1 else 0) =
      inactiveCount A := by
  unfold inactiveCount
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hc := h.cover i
  by_cases hf : (i, false) ∈ A <;> by_cases ht : (i, true) ∈ A <;>
    simp [hf, ht] at hc ⊢

private theorem step_total (hn : 0 < n) (h : TrianglePattern R D A F) :
    (∑ e : RailEdge (rails n : I → List (City I n)), patternStep n D A F e) +
        2 * D.card =
      Fintype.card I * n + D.card * n + 2 * F.card + 2 * inactiveCount A := by
  rw [Fintype.sum_sigma]
  simp_rw [rail_step_sum hn]
  have hp (i : I) :
      (if patternBase D A F i = 0 then 2 * (n - 1)
        else n * patternBase D A F i) + 2 * (if i ∈ D then 1 else 0) =
      n + n * (if i ∈ D then 1 else 0) +
        2 * (if i ∈ F then 1 else 0) +
        2 * (if (i, false) ∉ A ∨ (i, true) ∉ A then 1 else 0) := by
    by_cases hiD : i ∈ D
    · by_cases hiF : i ∈ F
      · have hf := (h.full i hiF).2.1
        have ht := (h.full i hiF).2.2
        simp [patternBase, hiD, hiF, hf, ht]
        omega
      · by_cases hf : (i, false) ∈ A
        · by_cases ht : (i, true) ∈ A
          · simp [patternBase, hiD, hiF, hf, ht]
            omega
          · simp [patternBase, hiD, hiF, hf, ht]
            omega
        · have ht := (h.cover i).resolve_left hf
          simp [patternBase, hiD, hiF, hf, ht]
          omega
    · have hf := (h.odd i hiD).1
      have ht := (h.odd i hiD).2
      have hiF : i ∉ F := fun hiF => hiD (h.full i hiF).1
      simp [patternBase, hiD, hiF, hf, ht]
  calc
    (∑ i, (if patternBase D A F i = 0 then 2 * (n - 1)
      else n * patternBase D A F i)) + 2 * D.card =
        ∑ i, ((if patternBase D A F i = 0 then 2 * (n - 1)
          else n * patternBase D A F i) + 2 * (if i ∈ D then 1 else 0)) := by
      rw [sum_add_distrib]
      simp [card_filter]
      ring
    _ = ∑ i, (n + n * (if i ∈ D then 1 else 0) +
        2 * (if i ∈ F then 1 else 0) +
        2 * (if (i, false) ∉ A ∨ (i, true) ∉ A then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      exact hp i
    _ = Fintype.card I * n + D.card * n + 2 * F.card +
        2 * inactiveCount A := by
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [inactive_count h]
      simp [card_filter]
      ring

private theorem cap_total (h : TrianglePattern R D A F)
    (htri : ∀ p, R (R (R p)) = p) :
    2 * (∑ p, patternCap R D A p) + 2 * inactiveCount A =
      2 * Fintype.card I + 2 * D.card := by
  let q : I × Bool → ℕ := fun p =>
    if p ∉ A then 0 else if p.1 ∈ D then 2 else 1
  have hp (i : I) :
      (∑ b : Bool, q (i, b)) +
          2 * (∑ b : Bool, if (i, b) ∉ A then 1 else 0) =
        2 + 2 * (if i ∈ D then 1 else 0) := by
    rw [Fintype.sum_bool, Fintype.sum_bool]
    by_cases hiD : i ∈ D
    · by_cases hf : (i, false) ∈ A <;> by_cases ht : (i, true) ∈ A <;>
        simp [q, hiD, hf, ht]
    · have hf := (h.odd i hiD).1
      have ht := (h.odd i hiD).2
      simp [q, hiD, hf, ht]
  have hpair : (∑ p, (patternCap R D A p + patternCap R D A (R.symm p))) =
      ∑ p, q p := by
    apply sum_congr rfl
    intro p _
    exact patternCap_pair h htri p
  have hsymm : (∑ p, patternCap R D A (R.symm p)) =
      ∑ p, patternCap R D A p := R.symm.sum_comp (patternCap R D A)
  calc
    2 * (∑ p, patternCap R D A p) + 2 * inactiveCount A =
        (∑ p, q p) + 2 * inactiveCount A := by
      rw [← hpair, sum_add_distrib, hsymm]
      omega
    _ = ∑ i, ((∑ b : Bool, q (i, b)) +
          2 * (∑ b : Bool, if (i, b) ∉ A then 1 else 0)) := by
      unfold inactiveCount
      rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
        sum_add_distrib, ← mul_sum]
    _ = ∑ i, (2 + 2 * (if i ∈ D then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      exact hp i
    _ = 2 * Fintype.card I + 2 * D.card := by
      simp_rw [sum_add_distrib, ← mul_sum]
      simp [card_filter]
      ring

/-- A triangle pattern gives step counts with the exact total-use identity. -/
theorem triangle_pattern_steps (hn : 0 < n) (h : TrianglePattern R D A F)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ d : RailEdge (rails n : I → List (City I n)) → ℕ,
      (∀ e, (d e : ZMod 2) = (patternBase D A F e.1 : ZMod 2)) ∧
      (∀ e, 0 < patternBase D A F e.1 → 0 < d e) ∧
      (∀ e f, e.1 = f.1 → d e = 0 → d f = 0 → e = f) ∧
      (∑ e, d e) + 2 * (∑ p, patternCap R D A p) =
        Fintype.card I * (n + 2) + D.card * n + 2 * F.card := by
  refine ⟨patternStep n D A F, patternStep_parity, patternStep_pos,
    patternStep_unique_zero, ?_⟩
  have hs := step_total hn h
  have hc := cap_total h htri
  rw [show Fintype.card I * (n + 2) =
    Fintype.card I * n + 2 * Fintype.card I by ring]
  omega

#print axioms triangle_pattern_steps

end

end RailBridge.Subdivision
