import RailForest

/-!
# Parity choices on paired ports

An involutive port matching permits arbitrary twin parity on a protected
set when each matching component meets its complement.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def bitValue (a : Bool) : ZMod 2 := if a then 1 else 0

private def asBool (a : ZMod 2) : Bool := decide (a = 1)

private theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem asBool_ne_of_sum (a c : ZMod 2) (h : a + c = 1) :
    asBool a ≠ asBool c := by
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;> simp_all [asBool]

private theorem xor_ne_of_sum (a c : ZMod 2) (p q : Bool)
    (h : a + c + bitValue p + bitValue q = 1) :
    (asBool a ^^ p) ≠ (asBool c ^^ q) := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;>
      cases p <;> cases q <;> simp_all [asBool, bitValue, htwo]
  all_goals exfalso; revert h; decide

private theorem zmod_two_eq_of_add_eq_zero (a c : ZMod 2) (h : a + c = 0) :
    a = c := by
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;> simp_all

theorem twin_parity (G : V × Bool → V × Bool)
    (hg : Function.Involutive G) (hn : ∀ j, j.1 ≠ (G j).1)
    (t : V → Bool) (b : Bool)
    (hc : ∀ u : V → Bool,
      (∀ j : V × Bool, u j.1 = u (G j).1) →
      (∀ x, u x = true → t x = b) → ∀ x, u x = false)
    (h : V × Bool → Bool) :
    ∃ z : V × Bool → Bool, (∀ j, z j ≠ z (G j)) ∧
      ∀ x, t x = b →
        (z (x, false) ^^ h (x, false)) ≠
          (z (x, true) ^^ h (x, true)) := by
  classical
  let e := Fintype.equivFin (V × Bool)
  let o : V × Bool → ZMod 2 := fun j ↦ if e j < e (G j) then 0 else 1
  have ho (j : V × Bool) : o j + o (G j) = 1 := by
    have hjne : j ≠ G j := fun hEq ↦ hn j (congrArg Prod.fst hEq)
    have hene : e j ≠ e (G j) := fun hEq ↦ hjne (e.injective hEq)
    by_cases hj : e j < e (G j)
    · have hnot : ¬e (G j) < e j := not_lt_of_ge (le_of_lt hj)
      simp [o, hj, hnot, hg j]
    · have hrev : e (G j) < e j := lt_of_le_of_ne (le_of_not_gt hj) hene.symm
      simp [o, hj, hrev, hg j]
  let R : Submodule (ZMod 2) (V → ZMod 2) := {
    carrier := {x | ∃ s : V × Bool → ZMod 2,
      (∀ j, s j = s (G j)) ∧ ∀ i,
        x i = if t i = b then s (i, false) + s (i, true) else 0}
    zero_mem' := ⟨0, fun _ ↦ rfl, by simp⟩
    add_mem' := by
      rintro x y ⟨a, ha, hax⟩ ⟨c, hc', hcy⟩
      refine ⟨a + c, ?_, ?_⟩
      · intro j
        exact congrArg₂ (fun w z ↦ w + z) (ha j) (hc' j)
      intro i
      rw [Pi.add_apply, hax, hcy]
      by_cases hi : t i = b <;> simp [hi]
      ac_rfl
    smul_mem' := by
      rintro q x ⟨a, ha, hax⟩
      refine ⟨q • a, fun j ↦ congrArg (q • .) (ha j), fun i ↦ ?_⟩
      rw [Pi.smul_apply, hax]
      by_cases hi : t i = b
      · simp only [hi, if_pos, Pi.smul_apply, smul_eq_mul]
        exact mul_add _ _ _
      · simp [hi] }
  let target : V → ZMod 2 := fun i ↦ if t i = b then
    1 + bitValue (h (i, false)) + bitValue (h (i, true)) +
      o (i, false) + o (i, true) else 0
  have htarget : target ∈ R := by
    apply (Submodule.Quotient.mk_eq_zero R).mp
    apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
    intro φ
    let ψ := φ.comp R.mkQ
    have hz (a : V → ZMod 2) (ha : a ∈ R) : ψ a = 0 := by
      change φ (R.mkQ a) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr ha, map_zero]
    let coeff : V → ZMod 2 := fun i ↦
      if t i = b then ψ (Pi.single i 1) else 0
    have hcoeff (j : V × Bool) : coeff j.1 = coeff (G j).1 := by
      let e : V × Bool → ZMod 2 := fun p ↦
        if p = j ∨ p = G j then 1 else 0
      have he : ∀ p, e p = e (G p) := by
        intro p
        have hjne : j ≠ G j := fun hEq ↦ hn j (congrArg Prod.fst hEq)
        by_cases hpj : p = j
        · subst p
          simp [e, hg j]
        by_cases hpG : p = G j
        · subst p
          simp [e, hg j]
        have hGpj : G p ≠ j := by
          intro hEq
          apply hpG
          calc
            p = G (G p) := (hg p).symm
            _ = G j := congrArg G hEq
        have hGpG : G p ≠ G j := fun hEq ↦ hpj (hg.injective hEq)
        simp [e, hpj, hpG, hGpj, hGpG]
      let r : V → ZMod 2 :=
        (if t j.1 = b then Pi.single j.1 1 else 0) +
          if t (G j).1 = b then Pi.single (G j).1 1 else 0
      have hr (i : V) : r i = if t i = b then
          e (i, false) + e (i, true) else 0 := by
        obtain ⟨x, s⟩ := j
        rcases hG : G (x, s) with ⟨y, q⟩
        have hxy : x ≠ y := by simpa [hG] using hn (x, s)
        by_cases hix : i = x
        · subst i
          by_cases htx : t x = b <;> by_cases hty : t y = b <;>
            cases s <;> cases q <;>
              simp [r, e, hG, hxy, Pi.single_apply, htx, hty]
        by_cases hiy : i = y
        · subst i
          by_cases htx : t x = b <;> by_cases hty : t y = b <;>
            cases s <;> cases q <;>
              simp [r, e, hG, hxy, hxy.symm, Pi.single_apply, htx, hty]
        by_cases htx : t x = b <;> by_cases hty : t y = b <;>
          cases s <;> cases q <;>
            simp [r, e, hG, hix, hiy, Pi.single_apply, htx, hty]
      have hrR : r ∈ R := ⟨e, he, hr⟩
      have hrz := hz r hrR
      simp only [r, map_add] at hrz
      by_cases hj : t j.1 = b
      · by_cases hGj : t (G j).1 = b
        · simp only [hj, hGj, if_pos, coeff]
          simp only [hj, hGj, if_pos, map_zero] at hrz
          exact zmod_two_eq_of_add_eq_zero _ _ hrz
        · simp only [hj, if_pos, hGj, if_neg, coeff]
          simpa [hj, hGj] using hrz
      · by_cases hGj : t (G j).1 = b
        · simp only [hj, if_neg, hGj, if_pos, coeff]
          have heq : ψ (Pi.single (G j).1 1) = 0 := by
            simpa [hj, hGj] using hrz
          exact heq.symm
        · simp [coeff, hj, hGj]
    let u : V → Bool := fun i ↦ decide (coeff i = 1)
    have huG (j : V × Bool) : u j.1 = u (G j).1 := by
      simp only [u, hcoeff j]
    have hut (i : V) (hi : u i = true) : t i = b := by
      by_cases hit : t i = b
      · exact hit
      have hc0 : coeff i = 0 := by simp [coeff, hit]
      have hui : u i = false := by simp [u, hc0]
      rw [hui] at hi
      contradiction
    have hu0 := hc u huG hut
    have hc0 (i : V) : coeff i = 0 := by
      rcases zmod_two_cases (coeff i) with hi | hi
      · exact hi
      have : u i = true := by simp [u, hi]
      simp [hu0 i] at this
    have hsingle (i : V) (hi : t i = b) : ψ (Pi.single i 1) = 0 := by
      simpa [coeff, hi] using hc0 i
    have hdecomp (a : V → ZMod 2) :
        a = ∑ i, a i • (Pi.single i (1 : ZMod 2) : V → ZMod 2) := by
      ext i
      simp [Pi.single_apply]
    change ψ target = 0
    rw [hdecomp target, map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_smul]
    by_cases hi : t i = b
    · rw [hsingle i hi, smul_zero]
    · simp [target, hi]
  obtain ⟨s, hsG, hs⟩ := htarget
  let z : V × Bool → Bool := fun j ↦ asBool (s j + o j)
  refine ⟨z, ?_, ?_⟩
  · intro j
    apply asBool_ne_of_sum
    calc
      (s j + o j) + (s (G j) + o (G j)) =
          (s j + s (G j)) + (o j + o (G j)) := by ac_rfl
      _ = 1 := by rw [← hsG j, ← two_mul, show (2 : ZMod 2) = 0 by decide,
        zero_mul, zero_add, ho]
  · intro x hx
    apply xor_ne_of_sum
    have htx := hs x
    simp only [target, if_pos hx] at htx
    calc
      (s (x, false) + o (x, false)) + (s (x, true) + o (x, true)) +
          bitValue (h (x, false)) + bitValue (h (x, true)) =
        (s (x, false) + s (x, true)) + o (x, false) + o (x, true) +
          bitValue (h (x, false)) + bitValue (h (x, true)) := by ac_rfl
      _ = 1 := by
        rw [← htx]
        ring_nf
        have htwo : (2 : ZMod 2) = 0 := by decide
        simp [htwo]

#print axioms twin_parity

end

end RailBridge
