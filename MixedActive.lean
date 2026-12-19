import FactorCuts

/-!
# Active ports for mixed rail degrees

Each color occurs on a rail not in `D`.
If a site has a port of a color with a rail not in `D`, the site has a minimum of two such ports.
-/

namespace CyclePorts

open Finset RailBridge

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (site : E × Bool → V)

/-- Each color occurs on a rail not in `D`, and each site with such a port has a minimum of two such ports. -/
theorem mixed_active
    (C : Equiv.Perm (E × Bool))
    (hc : ∀ i j, site i = site j ↔ C.SameCycle i j)
    (D : Finset E)
    (hd : ∀ v, 2 ≤ (univ.filter fun j : E × Bool => site j = v ∧ j.1 ∉ D).card)
    (P : Finset (E × Bool))
    (hpair : ∀ i, portDegree C P (i,false) + portDegree C P (i,true) = 2)
    (hpar : ∀ j, (portDegree C P j : ZMod 2) = if j.1 ∈ D then 0 else 1)
    (f : E → Bool) (hf : ∃ i j, f i ≠ f j)
    (hkeep : ∀ j ∈ P, f j.1 = f (C j).1) :
    (∀ b : Bool, ∃ e, f e = b ∧ e ∉ D) ∧
    (∀ b v, (∃ j : E × Bool, site j = v ∧ f j.1 = b ∧ j.1 ∉ D) →
      2 ≤ (univ.filter fun j : E × Bool => site j = v ∧ f j.1 = b ∧ j.1 ∉ D).card) := by
  constructor
  · intro b
    by_contra hall
    push_neg at hall
    have he : ∃ e, f e = b := by
      obtain ⟨u, v, huv⟩ := hf
      by_cases h : f u = b
      · exact ⟨u, h⟩
      · exact ⟨v, (by decide : ∀ a c d : Bool, a ≠ c → a ≠ d → c = d) _ _ _ huv h⟩
    obtain ⟨e₀, he₀⟩ := he
    have he₀D : e₀ ∈ D := hall e₀ he₀
    have hdeg0 : (portDegree C P (e₀, false) : ZMod 2) = 0 := by simpa [he₀D] using hpar (e₀, false)
    have hdeg1 : (portDegree C P (e₀, true) : ZMod 2) = 0 := by simpa [he₀D] using hpar (e₀, true)
    obtain ⟨a, ha⟩ := ZMod.eq_zero_iff_even.mp hdeg0
    obtain ⟨c, hc'⟩ := ZMod.eq_zero_iff_even.mp hdeg1
    have htwo : ∃ side : Bool, portDegree C P (e₀, side) = 2 := by
      have hp := hpair e₀
      by_cases h : portDegree C P (e₀, false) = 2
      · exact ⟨false, h⟩
      · exact ⟨true, by omega⟩
    obtain ⟨side, hside⟩ := htwo
    let j₀ : E × Bool := (e₀, side)
    let Q (j : E × Bool) : Prop := f j.1 = b ∧ portDegree C P j = 2
    have hQ0 : Q j₀ := ⟨he₀, hside⟩
    have hfwd (j : E × Bool) (hj : Q j) : Q (C j) := by
      have hjP : j ∈ P := by
        by_contra h
        have hdeg := hj.2
        simp only [portDegree, h, ↓reduceIte] at hdeg
        split_ifs at hdeg <;> omega
      have hfC : f (C j).1 = b := (hkeep j hjP).symm.trans hj.1
      have hCD : (C j).1 ∈ D := hall (C j).1 hfC
      have hparC : (portDegree C P (C j) : ZMod 2) = 0 := by simpa [hCD] using hpar (C j)
      obtain ⟨k, hk⟩ := ZMod.eq_zero_iff_even.mp hparC
      refine ⟨hfC, ?_⟩
      simp only [portDegree, Equiv.symm_apply_apply, hjP, ↓reduceIte] at hk ⊢
      split_ifs at hk ⊢ <;> omega
    have hpow (k : ℕ) : Q ((C ^ k) j₀) := by
      induction k with
      | zero => exact hQ0
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hfwd _ ih
    have hpos : 0 < (univ.filter fun j : E × Bool => site j = site j₀ ∧ j.1 ∉ D).card := by
      have := hd (site j₀)
      omega
    obtain ⟨j, hj⟩ := card_pos.mp hpos
    obtain ⟨_, hsite, hjD⟩ := mem_filter.mp hj
    obtain ⟨k, rfl⟩ := ((hc j₀ j).mp hsite.symm).exists_nat_pow_eq
    exact hjD (hall _ (hpow k).1)
  · intro b v ⟨j₀, hj₀⟩
    let S := univ.filter fun j : E × Bool => site j = v ∧ f j.1 = b
    let T := univ.filter fun j : E × Bool => site j = v ∧ f j.1 = b ∧ j.1 ∉ D
    have hT_eq : (T.card : ZMod 2) = ∑ j ∈ S, (portDegree C P j : ZMod 2) := by
      have hfilter : T = S.filter fun j => j.1 ∉ D := by
        ext j
        simp [S, T, and_assoc]
      rw [hfilter, card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro j _
      rw [hpar j]
      by_cases hj : j.1 ∈ D <;> simp [hj]
    let z (j : E × Bool) : ZMod 2 := if j ∈ S then 1 else 0
    have hsum := sum_ports C P z
    have hzero : (T.card : ZMod 2) = 0 := by
      rw [hT_eq]
      have he (j : E × Bool) (hj : j ∈ P) : z j + z (C j) = 0 := by
        have hsite := (hc j (C j)).mpr Equiv.Perm.SameCycle.rfl.apply_right
        have hsame : z (C j) = z j := by simp [z,S,← hsite,← hkeep j hj]
        rw [hsame]
        exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
      have h := hsum.symm.trans (sum_eq_zero he)
      simpa only [z,nsmul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter,
        filter_mem_eq_inter,univ_inter] using h
    obtain ⟨k, hk⟩ := ZMod.eq_zero_iff_even.mp hzero
    have hpos : 0 < T.card := card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
    change 2 ≤ T.card
    omega

#print axioms mixed_active

end CyclePorts
