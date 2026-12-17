import DominoPrice
import MetricCombs

/-!
# Comb inequalities from domino parity

A three-cell partition represents each tooth. The parity correction gives the rest
of the handle price.
-/

namespace Domino

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def toothPart (H T : Finset V) (v : V) : Fin 3 :=
  if v ∈ T then if v ∈ H then 1 else 2 else 0

private def toothCount (teeth : Finset (Finset V)) (v : V) : ℕ :=
  ∑ T ∈ teeth, if v ∈ T then 1 else 0

private def combHandle (H : Finset V) (teeth : Finset (Finset V)) (v : V) : ℕ :=
  (if v ∈ H then 1 else 0) + toothCount teeth v

omit [Fintype V] in
private theorem price_eq_comb (H : Finset V) (teeth : Finset (Finset V))
    (hd : ∀ A ∈ teeth, ∀ B ∈ teeth, A ≠ B → Disjoint A B) (u v : V) :
    price teeth (toothPart H) (combHandle H teeth) u v =
      delta H u v + ∑ T ∈ teeth, delta T u v := by
  classical
  by_cases hc : ∃ T ∈ teeth, u ∈ T ∧ v ∈ T
  · obtain ⟨T, hT, huT, hvT⟩ := hc
    have hother (R : Finset V) (hR : R ∈ teeth) (hne : R ≠ T) : u ∉ R ∧ v ∉ R := by
      have hdis := Finset.disjoint_left.mp (hd R hR T hT hne)
      exact ⟨fun huR => hdis huR huT, fun hvR => hdis hvR hvT⟩
    have huCount : toothCount teeth u = 1 := by
      unfold toothCount
      rw [sum_eq_single T]
      · simp [huT]
      · intro R hR hne
        simp [(hother R hR hne).1]
      · simp [hT]
    have hvCount : toothCount teeth v = 1 := by
      unfold toothCount
      rw [sum_eq_single T]
      · simp [hvT]
      · intro R hR hne
        simp [(hother R hR hne).2]
      · simp [hT]
    have hdelta : (∑ R ∈ teeth, delta R u v) = 0 := by
      apply sum_eq_zero
      intro R hR
      by_cases hRT : R = T
      · subst R
        simp [delta, huT, hvT]
      · have ho := hother R hR hRT
        simp [delta, ho.1, ho.2]
    have hcount : count teeth (toothPart H) u v = step (toothPart H T) u v := by
      unfold count
      rw [sum_eq_single T]
      · intro R hR hne
        have ho := hother R hR hne
        simp [step, toothPart, ho.1, ho.2]
      · exact fun hn => (hn hT).elim
    rw [price, extra, hcount, hdelta]
    by_cases huH : u ∈ H <;> by_cases hvH : v ∈ H <;>
      simp [step, toothPart, combHandle, huCount, hvCount, delta, huT, hvT, huH, hvH]
  · have hnot (T : Finset V) (hT : T ∈ teeth) : ¬ (u ∈ T ∧ v ∈ T) :=
      fun h => hc ⟨T, hT, h⟩
    have hcount : count teeth (toothPart H) u v =
        toothCount teeth u + toothCount teeth v := by
      unfold count toothCount
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro T hT
      have hn := hnot T hT
      by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T <;>
        by_cases huH : u ∈ H <;> by_cases hvH : v ∈ H <;>
          simp [step, toothPart, huT, hvT, huH, hvH,
            show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
            show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide] at hn ⊢
    have hdelta : (∑ T ∈ teeth, delta T u v) =
        (toothCount teeth u : ℝ) + toothCount teeth v := by
      unfold toothCount
      push_cast
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro T hT
      have hn := hnot T hT
      by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T <;>
        norm_num [delta, huT, hvT] at hn ⊢
    have hextra : extra teeth (toothPart H) (combHandle H teeth) u v = delta H u v := by
      unfold extra combHandle
      rw [hcount]
      by_cases huH : u ∈ H <;> by_cases hvH : v ∈ H
      all_goals simp [delta, huH, hvH]
      all_goals omega
    rw [price, hcount, hextra, hdelta]
    push_cast
    ring

private theorem tooth_surjective (H : Finset V) (teeth : Finset (Finset V))
    (hsize : 3 ≤ teeth.card)
    (hd : ∀ A ∈ teeth, ∀ B ∈ teeth, A ≠ B → Disjoint A B)
    (ht : ∀ A ∈ teeth, (A ∩ H).Nonempty ∧ (A ∩ Hᶜ).Nonempty)
    (T : Finset V) (hT : T ∈ teeth) : Function.Surjective (toothPart H T) := by
  classical
  obtain ⟨a, ha⟩ := (ht T hT).1
  obtain ⟨b, hb⟩ := (ht T hT).2
  have haT := (mem_inter.mp ha).1
  have haH := (mem_inter.mp ha).2
  have hbT := (mem_inter.mp hb).1
  have hbH := (mem_inter.mp hb).2
  have hex : ∃ R ∈ teeth, R ≠ T := by
    by_contra hn
    push_neg at hn
    have : teeth ⊆ {T} := fun R hR => by simp [hn R hR]
    have := card_le_card this
    simp at this
    omega
  obtain ⟨R, hR, hRT⟩ := hex
  obtain ⟨c, hcR⟩ := (ht R hR).1
  have hcRT : c ∈ R := (mem_inter.mp hcR).1
  have hcT : c ∉ T := fun hc => (Finset.disjoint_left.mp (hd R hR T hT hRT)) hcRT hc
  intro i
  fin_cases i
  · exact ⟨c, by simp [toothPart, hcT]⟩
  · exact ⟨a, by simp [toothPart, haT, haH]⟩
  · exact ⟨b, by simp [toothPart, hbT, mem_compl.mp hbH]⟩

/-- Domino parity inequalities imply each comb inequality. -/
theorem Feasible.combs {x : V → V → ℝ} (hx : Feasible x) : CombFeasible 3 x := by
  refine ⟨hx.1, ?_⟩
  intro H teeth hsize hodd _ hd ht
  have hsur : ∀ T ∈ teeth, Function.Surjective (toothPart H T) :=
    tooth_surjective H teeth hsize hd ht
  have h := hx.2 teeth (toothPart H) (combHandle H teeth) hsur hodd
  have hprice : price teeth (toothPart H) (combHandle H teeth) =
      fun u v => delta H u v + ∑ T ∈ teeth, delta T u v := by
    funext u v
    exact price_eq_comb H teeth hd u v
  rw [hprice, objective_add, objective_delta hx.1.symm, objective_sum] at h
  simp_rw [objective_delta hx.1.symm] at h
  exact h

#print axioms Feasible.combs

end

end Domino
