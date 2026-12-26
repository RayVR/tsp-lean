import RootChoice
import TriangleUniformPorts

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

private def rootPattern {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (o : I → Bool) : Pattern :=
  if r ∈ D then (3, oddBit R D o (r, false))
  else (if s = 1 then 1 else 0, !oddBit R D o (r, false))

private theorem rootPattern_parity {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (D : Finset I) (r : I) (s : Fin 3)
    (hs : s ≠ 0) (htri : ∀ p, R (R (R p)) = p)
    (hD : Matching R D)
    (hdist : r ∉ D →
      (mark R D (r, false)).1 ≠ (mark R D (r, true)).1)
    (o : I → Bool) :
    ∀ q, parity (rootPattern R D r s o) q = rootPorts R D r s o r q := by
  intro q
  by_cases hr : r ∈ D
  · have hshift : shift R D r s o = o := by
      funext z
      simp [shift, hr]
    have hfalse := odd_marked hD o hr false
    have htrue := odd_marked hD o hr true
    have hmfalse : mark R D (r, false) = (r, false) := by simp [mark, hr]
    have hmtrue : mark R D (r, true) = (r, true) := by simp [mark, hr]
    have hmf := mark_rotate_two htri hD (r, false)
    have hmt := mark_rotate_two htri hD (r, true)
    have heqf : oddBit R D o (R (R (r, false))) = oddBit R D o (r, false) := by
      apply not_ne_iff.mp
      intro hne
      exact (odd_pair htri hD o (r, false)).mp hne.symm hr
    have heqt : oddBit R D o (R (R (r, true))) = oddBit R D o (r, true) := by
      apply not_ne_iff.mp
      intro hne
      exact (odd_pair htri hD o (r, true)).mp hne.symm hr
    fin_cases q <;>
      simp [rootPattern, hr, parity, stateBit, baseBit, rootPorts, rootBit,
        hshift, hmf, hmt, hmfalse, hmtrue, heqf, heqt, hfalse, htrue, hs]
  · let p₀ : I × Bool := (r, false)
    let p₂ : I × Bool := (r, true)
    have hm₀ : mark R D p₀ ≠ (r, true) := by
      intro heq
      exact hr (by simpa [p₀, heq] using mark_mem hD p₀)
    have hm₂ : mark R D p₂ ≠ (r, true) := by
      intro heq
      exact hr (by simpa [p₂, heq] using mark_mem hD p₂)
    have hshift₀ : shift R D r s o (mark R D p₀).1 = o (mark R D p₀).1 := by
      dsimp only [p₀]
      unfold shift
      simp [hs, hr, hdist hr]
    have hodd₀ : oddBit R D (shift R D r s o) p₀ = oddBit R D o p₀ := by
      unfold oddBit active
      rw [hshift₀]
    have h₀ : rootBit R D r s o p₀ = oddBit R D o p₀ := by
      simp [rootBit, hodd₀, hs, hm₀]
    have h₂ : rootBit R D r s o p₂ =
        if s = 1 then oddBit R D o p₀ else !oddBit R D o p₀ := by
      have hroot : rootBit R D r s o p₂ =
          oddBit R D (shift R D r s o) p₂ := by
        simp [rootBit, hs, hm₂]
      rw [hroot]
      change (active R D (shift R D r s o) p₂ ^^
        decide ((R (R p₂)).1 ∈ D)) = _
      unfold active
      have hshift₂ : shift R D r s o (mark R D p₂).1 =
          Bool.xor (mark R D p₂).2 (Bool.not (
            Bool.xor (oddBit R D o p₀)
              (Bool.xor (decide (s = 2)) (decide ((R (R p₂)).1 ∈ D))))) := by
        dsimp only [p₂]
        simp [shift, p₀, hs, hr]
      rw [hshift₂]
      generalize (mark R D p₂).2 = M
      generalize (oddBit R D o p₀) = A
      generalize decide ((R (R p₂)).1 ∈ D) = C
      fin_cases s <;> cases M <;> cases A <;> cases C <;> simp_all
    have hpair (p : I × Bool) (hp : p.1 ∉ D) :
        rootBit R D r s o p ≠ rootBit R D r s o (R (R p)) := by
      have ho := (odd_pair htri hD (shift R D r s o) p).2 hp
      have hm := mark_rotate_two htri hD p
      unfold rootBit
      rw [hm]
      intro heq
      apply ho
      exact Bool.xor_left_inj.mp heq
    have h₁ : rootBit R D r s o (R (R p₀)) = !oddBit R D o p₀ := by
      have hp := hpair p₀ hr
      rw [h₀] at hp
      exact Bool.eq_not_iff.mpr hp.symm
    have h₃ : rootBit R D r s o (R (R p₂)) =
        !(if s = 1 then oddBit R D o p₀ else !oddBit R D o p₀) := by
      have hp := hpair p₂ hr
      rw [h₂] at hp
      exact Bool.eq_not_iff.mpr hp.symm
    fin_cases q <;>
      simp [rootPattern, hr, parity, stateBit, baseBit, rootPorts, p₀, p₂,
        h₀, h₁, h₂, h₃] <;>
      fin_cases s <;> simp_all

theorem root_law {I : Type} [Fintype I] [DecidableEq I]
    {R : Equiv.Perm (I × Bool)} {k : ℕ} {D : Fin (3 * k) → Finset I}
    (hk : 0 < k) (htri : ∀ p, R (R (R p)) = p)
    (hd : ∀ j, Matching R (D j))
    (hfreq : ∀ i, (univ.filter fun j => i ∈ D j).card = k)
    (hdist : ∀ j i, i ∉ D j →
      (mark R (D j) (i, false)).1 ≠ (mark R (D j) (i, true)).1)
    (r : I) (s : Fin 3)
    (φ : Fin (3*k) × (I → Bool) → I → Bool)
    (hc : ∀ x, φ (x.1, fun i => !x.2 i) = fun i => !φ x i)
    (hzero : s = 0 → φ = Prod.snd) :
    ∃ t : Fin (3 * k) × (I → Bool) → Pattern,
      Projects law t (corner s) ∧
        ∀ x q, parity (t x) q = rootPorts R (D x.1) r s (φ x) r q := by
  by_cases hs : s = 0
  · obtain rfl := hzero hs
    subst s
    obtain ⟨t, ht, hp⟩ := uniform_ports hk htri hd hfreq hdist r
    refine ⟨t, ht, fun x q => ?_⟩
    rw [hp x q]
    have hshift : shift R (D x.1) r 0 x.2 = x.2 := by
      funext z
      simp [shift]
    fin_cases q <;> simp [ports, rootPorts, rootBit, hshift]
  · let t : Fin (3 * k) × (I → Bool) → Pattern := fun x =>
      rootPattern R (D x.1) r s (φ x)
    have hmark : ∑ x : Fin (3 * k) × (I → Bool),
        law x * (if r ∈ D x.1 then (1 : ℝ) else 0) = 1 / 3 :=
      mark_mass hk hfreq r
    have hcompl : ∑ x : Fin (3 * k) × (I → Bool),
        law x * (if r ∉ D x.1 then (1 : ℝ) else 0) = 2 / 3 := by
      have htot := total_law (I := I) hk
      have hsplit : ∀ x : Fin (3 * k) × (I → Bool),
          law x * (if r ∉ D x.1 then (1 : ℝ) else 0) =
            law x - law x * (if r ∈ D x.1 then (1 : ℝ) else 0) := by
        intro x
        by_cases hr : r ∈ D x.1 <;> simp [hr]
      simp_rw [hsplit, sum_sub_distrib]
      linarith
    have hfst (x : Fin (3 * k) × (I → Bool)) :
        (t x).1 = if r ∈ D x.1 then 3 else if s = 1 then 1 else 0 := by
      by_cases hr : r ∈ D x.1 <;> simp [t, rootPattern, hr]
    have h3 : (∑ x : Fin (3 * k) × (I → Bool),
        law x * (if (t x).1 = 3 then (1 : ℝ) else 0)) = 1 / 3 := by
      rw [← hmark]
      refine sum_congr rfl fun x _ => ?_
      rw [hfst x]
      by_cases hr : r ∈ D x.1
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        split <;> simp +decide
    have hmain : (∑ x : Fin (3 * k) × (I → Bool),
        law x * (if (t x).1 = (if s = 1 then (1 : Fin 4) else 0) then (1 : ℝ) else 0)) = 2 / 3 := by
      rw [← hcompl]
      refine sum_congr rfl fun x _ => ?_
      rw [hfst x]
      by_cases hr : r ∈ D x.1
      · simp only [hr, ↓reduceIte]
        split <;> simp +decide
      · simp [hr]
    have hzero (a : Fin 4) (ha3 : a ≠ 3) (ham : a ≠ if s = 1 then (1 : Fin 4) else 0) :
        (∑ x : Fin (3 * k) × (I → Bool),
          law x * (if (t x).1 = a then (1 : ℝ) else 0)) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      rw [hfst x]
      by_cases hr : r ∈ D x.1
      · simp [hr, ha3.symm]
      · simp [hr, ham.symm]
    refine ⟨t, pattern_law ?_ ?_, fun x =>
      rootPattern_parity R (D x.1) r s hs htri (hd x.1) (hdist x.1 r) (φ x)⟩
    · intro j o
      have h := hc (j,o)
      dsimp only at h
      by_cases hr : r ∈ D j <;> simp [t, rootPattern, hr, h, odd_compl]
    · intro a b
      simp only [mul_ite, mul_one, mul_zero] at h3 hmain hzero
      have h12 : s = 1 ∨ s = 2 := by
        revert hs
        fin_cases s <;> decide
      rcases h12 with rfl | rfl
      · simp only [↓reduceIte] at hmain
        fin_cases a <;>
          simp +decide [corner, h3, hmain,
            hzero 0 (by decide) (by decide),
            hzero 2 (by decide) (by decide)] <;>
          norm_num
      · simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hmain
        fin_cases a <;>
          simp +decide [corner, h3, hmain,
            hzero 1 (by decide) (by decide),
            hzero 2 (by decide) (by decide)] <;>
          norm_num

#print axioms root_law

end
end CutParityLaw.Triangles
