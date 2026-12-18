import OddMatching
import RailPoint

/-!
# A fractional perfect matching at one third

An odd cut divides an odd number of rails. If it divides only
one rail, it must also divide a cap cycle.
-/

namespace RailBridge

open Finset FractionalCuts CutObjectives
open scoped BigOperators

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def capThirds (C : Equiv.Perm (I × Bool)) (a b : I × Bool) : ℝ :=
  (2 / 3) * ((if b = C a then 1 else 0) +
    (if a = C b then 1 else 0) +
    (if b = (a.1, !a.2) then 1 else 0))

omit [Fintype I] [DecidableEq I] in
private theorem rail_flip_iff (a b : I × Bool) :
    b = (a.1, !a.2) ↔ a = (b.1, !b.2) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  cases s <;> cases t <;> simp [eq_comm]

omit [Fintype I] in
theorem capThirds_symm (C : Equiv.Perm (I × Bool)) (a b : I × Bool) :
    capThirds C a b = capThirds C b a := by
  unfold capThirds
  rw [if_congr (rail_flip_iff a b) rfl rfl]
  ring

omit [Fintype I] in
private theorem capThirds_diag (C : Equiv.Perm (I × Bool))
    (hC : ∀ j, j.1 ≠ (C j).1) (a : I × Bool) : capThirds C a a = 0 := by
  have hCa : C a ≠ a := fun h ↦ hC a (congrArg Prod.fst h).symm
  have haC : a ≠ C a := Ne.symm hCa
  obtain ⟨i, s⟩ := a
  cases s <;> simp [capThirds, hCa, haC]

omit [Fintype I] in
private theorem capThirds_nonneg (C : Equiv.Perm (I × Bool)) (a b : I × Bool) :
    0 ≤ capThirds C a b := by
  unfold capThirds
  positivity

private theorem capThirds_row (C : Equiv.Perm (I × Bool)) (a : I × Bool) :
    ∑ b, capThirds C a b = 2 := by
  unfold capThirds
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have hfirst : (∑ b, if b = C a then (1 : ℝ) else 0) = 1 := by simp
  have hsecond : (∑ b, if a = C b then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (C.symm a)]
    · simp
    · intro b _ hb
      have hne : C b ≠ a := by
        intro h
        exact hb (C.injective (h.trans (C.apply_symm_apply a).symm))
      have hne' : a ≠ C b := Ne.symm hne
      simp [hne']
    · simp
  have hrail : (∑ b, if b = (a.1, !a.2) then (1 : ℝ) else 0) = 1 := by simp
  rw [hfirst, hsecond, hrail]
  norm_num

private def splitRails (S : Finset (I × Bool)) : Finset I :=
  Finset.univ.filter fun i ↦ decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S)

private def splitCaps (C : Equiv.Perm (I × Bool))
    (S : Finset (I × Bool)) : Finset (I × Bool) :=
  Finset.univ.filter fun a ↦ decide (a ∈ S) ≠ decide (C a ∈ S)

private theorem objective_cap_edges (C : Equiv.Perm (I × Bool))
    (d : (I × Bool) → (I × Bool) → ℝ)
    (hd : ∀ a b, d a b = d b a) :
    objective d (fun a b ↦
      (if b = C a then (1 : ℝ) else 0) + if a = C b then 1 else 0) =
      ∑ a, d a (C a) := by
  unfold objective
  simp only [mul_add, Finset.sum_add_distrib]
  have hforward : (∑ a, ∑ b, d a b * if b = C a then (1 : ℝ) else 0) =
      ∑ a, d a (C a) := by simp
  have hback : (∑ a, ∑ b, d a b * if a = C b then (1 : ℝ) else 0) =
      ∑ a, d a (C a) := by
    rw [Finset.sum_comm]
    simpa only [hd] using hforward
  rw [hforward, hback]
  ring

private theorem objective_rail_edges
    (d : (I × Bool) → (I × Bool) → ℝ) :
    objective d (fun a b ↦ if b = (a.1, !a.2) then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * ∑ a, d a (a.1, !a.2) := by
  unfold objective
  simp

private theorem sum_delta_caps (C : Equiv.Perm (I × Bool))
    (S : Finset (I × Bool)) :
    (∑ a, delta S a (C a)) = (splitCaps C S).card := by
  unfold splitCaps delta
  simpa using (Finset.sum_boole (α := ℝ)
    (fun a : I × Bool ↦ decide (a ∈ S) ≠ decide (C a ∈ S)) Finset.univ)

private theorem sum_delta_rails (S : Finset (I × Bool)) :
    (∑ a, delta S a (a.1, !a.2)) = 2 * (splitRails S).card := by
  unfold splitRails
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, delta, Bool.not_true, Bool.not_false]
  have hterm (i : I) :
      (if decide ((i, true) ∈ S) ≠ decide ((i, false) ∈ S) then (1 : ℝ) else 0) +
        (if decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S) then (1 : ℝ) else 0) =
        2 * if decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S) then (1 : ℝ) else 0 := by
    by_cases h : decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S)
    · have hr : decide ((i, true) ∈ S) ≠ decide ((i, false) ∈ S) := Ne.symm h
      norm_num [h, hr]
    · have hr : ¬decide ((i, true) ∈ S) ≠ decide ((i, false) ∈ S) := by
        exact not_ne_iff.mpr (not_ne_iff.mp h).symm
      norm_num [h, hr]
  rw [show (∑ i, ((if decide ((i, true) ∈ S) ≠ decide ((i, false) ∈ S) then (1 : ℝ) else 0) +
      (if decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S) then (1 : ℝ) else 0))) =
      ∑ i, 2 * (if decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S) then (1 : ℝ) else 0) by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i]
  rw [← Finset.mul_sum]
  rw [Finset.sum_boole]

private theorem capThirds_cut (C : Equiv.Perm (I × Bool))
    (S : Finset (I × Bool)) :
    cutWeight (capThirds C) S =
      (2 / 3 : ℝ) * ((splitCaps C S).card + (splitRails S).card) := by
  rw [← objective_delta (capThirds_symm C) S]
  unfold capThirds
  change objective (delta S) (fun a b : I × Bool ↦
      (2 / 3 : ℝ) *
        (((if b = C a then 1 else 0) + if a = C b then 1 else 0) +
          if b = (a.1, !a.2) then 1 else 0)) = _
  rw [objective_comm, objective_mul, objective_add]
  rw [objective_comm (fun a b : I × Bool ↦
    (if b = C a then (1 : ℝ) else 0) + if a = C b then 1 else 0) (delta S)]
  rw [objective_comm (fun a b : I × Bool ↦
    if b = (a.1, !a.2) then (1 : ℝ) else 0) (delta S)]
  rw [objective_cap_edges C (delta S) (delta_symm S), objective_rail_edges,
    sum_delta_caps, sum_delta_rails]
  ring

private theorem odd_splitRails (S : Finset (I × Bool))
    (hS : Odd S.card) : Odd (splitRails S).card := by
  have hcast : (S.card : ZMod 2) = ((splitRails S).card : ZMod 2) := by
    have hSsum : (S.card : ZMod 2) =
        ∑ a : I × Bool, if a ∈ S then 1 else 0 := by
      have h := Finset.sum_boole (α := ZMod 2) (fun a : I × Bool ↦ a ∈ S) Finset.univ
      rw [show Finset.univ.filter (fun a : I × Bool ↦ a ∈ S) = S by ext; simp] at h
      exact h.symm
    have hRsum : ((splitRails S).card : ZMod 2) =
        ∑ i : I, if decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S) then 1 else 0 := by
      have h := Finset.sum_boole (α := ZMod 2)
        (fun i : I ↦ decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S)) Finset.univ
      simpa [splitRails] using h.symm
    rw [hSsum, hRsum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool]
    by_cases hf : (i, false) ∈ S
    · by_cases ht : (i, true) ∈ S
      · simp only [hf, ht, if_true, decide_true, ne_eq, not_true_eq_false]
        exact ZMod.natCast_self 2
      · simp [hf, ht]
    · by_cases ht : (i, true) ∈ S <;> simp [hf, ht]
  apply Nat.not_even_iff_odd.mp
  intro hEven
  rcases hS with ⟨s, hs⟩
  rcases hEven with ⟨r, hr⟩
  have hsCast : (S.card : ZMod 2) = 1 := by
    rw [hs]
    push_cast
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2]
    ring
  have hrCast : ((splitRails S).card : ZMod 2) = 0 := by
    rw [hr]
    push_cast
    rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
  rw [hsCast, hrCast] at hcast
  exact one_ne_zero hcast

private theorem perm_change_not_one (C : Equiv.Perm (I × Bool))
    (S : Finset (I × Bool)) : (splitCaps C S).card ≠ 1 := by
  intro hone
  obtain ⟨a, ha⟩ := card_eq_one.mp hone
  have haMem : a ∈ splitCaps C S := by simp [ha]
  have htwo := RailMixture.transition_two C (fun j => decide (j ∈ S))
    ⟨a, (mem_filter.mp haMem).2⟩
  rw [sum_boole] at htwo
  have htwo' : 2 ≤ (splitCaps C S).card := by exact_mod_cast htwo
  omega

private theorem one_rail_forces_two_caps
    (C : Equiv.Perm (I × Bool))
    (hC : ∀ a, a.1 ≠ (C a).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (Finset.univ.filter fun a : I × Bool ↦ g a.1 ≠ g (C a).1).card)
    (S : Finset (I × Bool)) (hone : (splitRails S).card = 1) :
    2 ≤ (splitCaps C S).card := by
  by_contra hsmall
  have hlt : (splitCaps C S).card < 2 := by omega
  have hzero : (splitCaps C S).card = 0 := by
    have hne := perm_change_not_one C S
    omega
  have hcap (a : I × Bool) : decide (a ∈ S) = decide (C a ∈ S) := by
    have hempty : splitCaps C S = ∅ := Finset.card_eq_zero.mp hzero
    have ha : a ∉ splitCaps C S := by simp [hempty]
    simpa [splitCaps] using ha
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
  have hiSplit : decide ((i, false) ∈ S) ≠ decide ((i, true) ∈ S) := by
    have : i ∈ splitRails S := by simp [hi]
    simpa [splitRails] using this
  have hsame (k : I) (hki : k ≠ i) :
      decide ((k, false) ∈ S) = decide ((k, true) ∈ S) := by
    have hk : k ∉ splitRails S := by simp [hi, hki]
    simpa [splitRails] using hk
  let g : I → Bool := fun k ↦ decide ((k, false) ∈ S)
  have g_node (a : I × Bool) (hai : a.1 ≠ i) :
      g a.1 = decide (a ∈ S) := by
    obtain ⟨k, b⟩ := a
    cases b with
    | false => rfl
    | true => exact hsame k hai
  have hg : PathSubtour.Nonconstant g := by
    let a₀ := C (i, false)
    let a₁ := C (i, true)
    have ha₀ : a₀.1 ≠ i := Ne.symm (hC (i, false))
    have ha₁ : a₁.1 ≠ i := Ne.symm (hC (i, true))
    refine ⟨a₀.1, a₁.1, ?_⟩
    calc
      g a₀.1 = decide (a₀ ∈ S) := g_node a₀ ha₀
      _ = decide ((i, false) ∈ S) := (hcap (i, false)).symm
      _ ≠ decide ((i, true) ∈ S) := hiSplit
      _ = decide (a₁ ∈ S) := hcap (i, true)
      _ = g a₁.1 := (g_node a₁ ha₁).symm
  let G := Finset.univ.filter fun a : I × Bool ↦ g a.1 ≠ g (C a).1
  have hG : G ⊆ {(i, true), C.symm (i, true)} := by
    intro a ha
    have hcross : g a.1 ≠ g (C a).1 := (Finset.mem_filter.mp ha).2
    by_cases hai : a.1 = i
    · obtain ⟨k, b⟩ := a
      simp only at hai
      subst k
      cases b with
      | true => simp
      | false =>
          have htarget : (C (i, false)).1 ≠ i := Ne.symm (hC (i, false))
          exfalso
          apply hcross
          calc
            g (i, false).1 = decide ((i, false) ∈ S) := rfl
            _ = decide (C (i, false) ∈ S) := hcap (i, false)
            _ = g (C (i, false)).1 := (g_node (C (i, false)) htarget).symm
    · by_cases hCai : (C a).1 = i
      · cases hb : (C a).2 with
        | false =>
            have hCa : C a = (i, false) := Prod.ext hCai hb
            exfalso
            apply hcross
            calc
              g a.1 = decide (a ∈ S) := g_node a hai
              _ = decide (C a ∈ S) := hcap a
              _ = decide ((i, false) ∈ S) := by rw [hCa]
              _ = g (C a).1 := by rw [hCa]
        | true =>
            have hCa : C a = (i, true) := Prod.ext hCai hb
            have heq : a = C.symm (i, true) := by
              apply C.injective
              rw [hCa]
              simp
            simp [heq]
      · exfalso
        apply hcross
        calc
          g a.1 = decide (a ∈ S) := g_node a hai
          _ = decide (C a ∈ S) := hcap a
          _ = g (C a).1 := (g_node (C a) hCai).symm
  have hGcard : G.card ≤ 2 := by
    calc
      G.card ≤ ({(i, true), C.symm (i, true)} : Finset (I × Bool)).card :=
        Finset.card_le_card hG
      _ ≤ 2 := by
        calc
          ({(i, true), C.symm (i, true)} : Finset (I × Bool)).card =
              ({(i, true)} ∪ {C.symm (i, true)} : Finset (I × Bool)).card := by rfl
          _ ≤ ({(i, true)} : Finset (I × Bool)).card +
              ({C.symm (i, true)} : Finset (I × Bool)).card := Finset.card_union_le _ _
          _ = 2 := by simp
  have hlarge := h4 g hg
  change 4 ≤ G.card at hlarge
  omega

theorem thirds_point
    (C : Equiv.Perm (I × Bool))
    (hC : ∀ a, a.1 ≠ (C a).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (Finset.univ.filter fun a : I × Bool ↦ g a.1 ≠ g (C a).1).card) :
    OddMatching.Point (capThirds C) := by
  refine ⟨capThirds_symm C, capThirds_diag C hC, capThirds_nonneg C,
    capThirds_row C, ?_⟩
  intro S hodd
  rw [capThirds_cut]
  have hrails := odd_splitRails S hodd
  have hsum : 3 ≤ (splitCaps C S).card + (splitRails S).card := by
    by_cases hthree : 3 ≤ (splitRails S).card
    · omega
    · have hone : (splitRails S).card = 1 := by
        obtain ⟨n, hn⟩ := hrails
        omega
      have hcaps := one_rail_forces_two_caps C hC h4 S hone
      omega
  have hsumR : (3 : ℝ) ≤
      ((splitCaps C S).card + (splitRails S).card : ℕ) := by
    exact_mod_cast hsum
  norm_num at ⊢ hsumR
  linarith

#print axioms RailBridge.thirds_point

end

end RailBridge
