import BallPrices
import MissingRectangle

/-!
# Phase bounds below ten

An integer pseudometric with objective below ten has diameter at most four.
Phase prices and metric-ball prices give local restrictions.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} {d : V → V → ℕ} {p : V → Bool}

omit [Fintype V] [DecidableEq V] in
private theorem phase_eq_of_even
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    {a b : V} (h : d a b % 2 = 0) : p a = p b := by
  have hphase := hp a b
  rw [h] at hphase
  revert hphase
  cases p a <;> cases p b <;> decide

omit [Fintype V] [DecidableEq V] in
private theorem phase_ne_of_odd
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    {a b : V} (h : d a b % 2 = 1) : p a ≠ p b := by
  have hphase := hp a b
  rw [h] at hphase
  revert hphase
  cases p a <;> cases p b <;> decide

/-- An objective below ten forces diameter at most four. -/
theorem SubtourFeasible.phase_diameter_four (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (_hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun i j ↦ (d i j : ℝ)) x < 10) :
    ∀ a b, d a b ≤ 4 := by
  intro a b
  have hbound := hx.twice_distance hs hd ht a b
  have hstrict := hbound.trans_lt hf
  have hn : d a b < 5 := by
    exact_mod_cast (show (d a b : ℝ) < 5 by linarith)
  omega

/-- A separated set in one phase has at most four vertices. -/
theorem SubtourFeasible.phase_class_card_four (hx : SubtourFeasible x)
    [Nonempty V]
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun i j ↦ (d i j : ℝ)) x < 10)
    (q : Bool) (A : Finset V) (hq : ∀ i ∈ A, p i = q)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < d i j) :
    A.card ≤ 4 := by
  by_cases hA : A.card < 2
  · omega
  have hprice := hx.phase_price hs hd ht hp A (by omega) hsep q hq
    (Classical.choice inferInstance) 0 (by simp)
  have hstrict := hprice.trans_lt hf
  norm_num at hstrict
  have hn : A.card < 5 := by
    exact_mod_cast (show (A.card : ℝ) < 5 by linarith)
  omega

/-- Two points at distance four from one center have zero mutual distance. -/
theorem SubtourFeasible.distance_four_zero (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun i j ↦ (d i j : ℝ)) x < 10)
    (a b c : V) (hab : d a b = 4) (hac : d a c = 4) :
    d b c = 0 := by
  by_contra hbc
  have hne : b ≠ c := by
    intro h
    subst c
    exact hbc (hd b)
  have hphase : p b = p c := by
    exact (phase_eq_of_even hp (a := a) (b := b) (by simp [hab])).symm.trans
      (phase_eq_of_even hp (a := a) (b := c) (by simp [hac]))
  have hcard : ({b, c} : Finset V).card = 2 := by simp [hne]
  have hprice := hx.phase_price hs hd ht hp {b, c} hcard.ge (by
    intro i hi j hj hij
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | contradiction | exact Nat.pos_of_ne_zero hbc |
        rw [hs]; exact Nat.pos_of_ne_zero hbc) (p b) (by simp [hphase]) a 3 (by
          simp [hab, hac])
  rw [hcard] at hprice
  have := hprice.trans_lt hf
  norm_num at this

/-- No triangle has sides of length four, three, and three. -/
theorem SubtourFeasible.four_three_not_three (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (_hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun i j ↦ (d i j : ℝ)) x < 10)
    (a b c : V) (hab : d a b = 4) (hac : d a c = 3) :
    d b c ≠ 3 := by
  intro hbc
  let center : Fin 3 → V := ![a, b, c]
  let radius : Fin 3 → ℝ := ![2, 2, 1]
  have hprice := hx.ball_prices d hs hd ht (univ : Finset (Fin 3)) (by decide)
    center radius (by intro i _; fin_cases i <;> norm_num [radius]) (by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j <;>
        norm_num [center, radius, hs, hab, hac, hbc] at *)
  have hstrict := hprice.trans_lt hf
  norm_num [radius, Fin.sum_univ_succ] at hstrict

/-- Three points at distance three from one center contain a zero-distance pair. -/
theorem SubtourFeasible.three_star_zero (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun i j ↦ (d i j : ℝ)) x < 10)
    (a b c e : V) (hab : d a b = 3) (hac : d a c = 3)
    (hae : d a e = 3) :
    d b c = 0 ∨ d b e = 0 ∨ d c e = 0 := by
  by_contra hzero
  push_neg at hzero
  rcases hzero with ⟨hbc, hbe, hce⟩
  have hbcNe : b ≠ c := fun h ↦ hbc (h ▸ hd b)
  have hbeNe : b ≠ e := fun h ↦ hbe (h ▸ hd b)
  have hceNe : c ≠ e := fun h ↦ hce (h ▸ hd c)
  have hba : p b ≠ p a := by
    exact phase_ne_of_odd hp (a := b) (b := a) (by rw [hs, hab])
  have hca : p c ≠ p a := by
    exact phase_ne_of_odd hp (a := c) (b := a) (by rw [hs, hac])
  have hea : p e ≠ p a := by
    exact phase_ne_of_odd hp (a := e) (b := a) (by rw [hs, hae])
  have hprice := hx.missing_rectangle hs hd ht hp {a} {b, c, e}
    (by simp) (by simp) (by simp) (by
      intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | contradiction | exact Nat.pos_of_ne_zero hbc |
          exact Nat.pos_of_ne_zero hbe | exact Nat.pos_of_ne_zero hce |
          rw [hs]; exact Nat.pos_of_ne_zero hbc |
          rw [hs]; exact Nat.pos_of_ne_zero hbe |
          rw [hs]; exact Nat.pos_of_ne_zero hce)
    (p a) (by simp) (by simp [hba, hca, hea]) (by
      intro u hu v hv
      simp only [mem_singleton] at hu
      subst u
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> omega)
  have hcard : ({b, c, e} : Finset V).card = 3 := by simp [hbcNe, hbeNe, hceNe]
  rw [hcard] at hprice
  have := hprice.trans_lt hf
  norm_num at this

/-- A distance-three rectangle has a zero-distance diagonal. -/
theorem SubtourFeasible.three_rectangle_zero (hx : SubtourFeasible x)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun i j ↦ (d i j : ℝ)) x < 10)
    (a b c e : V) (hac : d a c = 3) (hae : d a e = 3)
    (hbc : d b c = 3) (hbe : d b e = 3) :
    d a b = 0 ∨ d c e = 0 := by
  by_contra hzero
  push_neg at hzero
  rcases hzero with ⟨hab, hce⟩
  have habNe : a ≠ b := fun h ↦ hab (h ▸ hd a)
  have hceNe : c ≠ e := fun h ↦ hce (h ▸ hd c)
  have hca : p c ≠ p a := by
    exact phase_ne_of_odd hp (a := c) (b := a) (by rw [hs, hac])
  have hea : p e ≠ p a := by
    exact phase_ne_of_odd hp (a := e) (b := a) (by rw [hs, hae])
  have hba : p b = p a := by
    have h₁ := phase_ne_of_odd hp (a := b) (b := c) (by simp [hbc])
    revert h₁ hca
    cases p a <;> cases p b <;> cases p c <;> decide
  have hprice := hx.missing_rectangle hs hd ht hp {a, b} {c, e}
    (by simp) (by simp) (by
      intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | contradiction | exact Nat.pos_of_ne_zero hab |
          rw [hs]; exact Nat.pos_of_ne_zero hab) (by
      intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | contradiction | exact Nat.pos_of_ne_zero hce |
          rw [hs]; exact Nat.pos_of_ne_zero hce)
    (p a) (by simp [hba]) (by simp [hca, hea]) (by
      intro u hu v hv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega)
  have hAcard : ({a, b} : Finset V).card = 2 := by simp [habNe]
  have hBcard : ({c, e} : Finset V).card = 2 := by simp [hceNe]
  rw [hAcard, hBcard] at hprice
  have := hprice.trans_lt hf
  norm_num at this

#print axioms SubtourFeasible.phase_diameter_four
#print axioms SubtourFeasible.phase_class_card_four
#print axioms SubtourFeasible.distance_four_zero
#print axioms SubtourFeasible.four_three_not_three
#print axioms SubtourFeasible.three_star_zero
#print axioms SubtourFeasible.three_rectangle_zero

end
end FractionalCuts
