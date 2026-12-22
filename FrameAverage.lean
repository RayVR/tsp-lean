import FrameBits

/-!
# Uniform local rows

The free edge bits make each local row uniform. The matching schedule makes
each port the matching port with equal frequency.
-/

namespace RailBridge.Branch
open Finset
noncomputable section

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq E]
  {d : B × Fin 3 ≃ E × Bool} {s : Option E} {k : ℕ}

private theorem sum_two_bits {a b : E} (hab : a ≠ b) (u v : Bool)
    (g : Bool → Bool → ℝ) :
    4 * (∑ r : E → Bool, g (r a ^^ u) (r b ^^ v)) =
      Fintype.card (E → Bool) * ∑ p : Bool × Bool, g p.1 p.2 := by
  let b' : {e : E // e ≠ a} := ⟨b, hab.symm⟩
  let split := (Equiv.piSplitAt a (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.refl Bool)
      (Equiv.piSplitAt b' (fun _ => Bool)))
  have hsum : (∑ r : E → Bool, g (r a ^^ u) (r b ^^ v)) =
      ∑ q : Bool × (Bool × ({e : {e : E // e ≠ a} // e ≠ b'} → Bool)),
        g (q.1 ^^ u) (q.2.1 ^^ v) := by
    simpa [split, b'] using Equiv.sum_comp split
      (fun q => g (q.1 ^^ u) (q.2.1 ^^ v))
  have hcard := Fintype.card_congr split
  simp only [Fintype.card_prod, Fintype.card_bool] at hcard
  have hcard' : (Fintype.card (E → Bool) : ℝ) =
      4 * Fintype.card ({e : {e : E // e ≠ a} // e ≠ b'} → Bool) := by
    calc
      (Fintype.card (E → Bool) : ℝ) =
          ((2 * (2 * Fintype.card ({e : {e : E // e ≠ a} // e ≠ b'} → Bool)) : ℕ) : ℝ) := by
            exact_mod_cast hcard
      _ = _ := by push_cast; ring
  rw [hsum, hcard', Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  cases u <;> cases v <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Fintype.sum_bool] <;> ring

omit [Fintype B] in
private theorem index_sum (F : Frame d s k) (b : B) (g : Fin 3 → ℝ) :
    (∑ i : Fin (3*k), g (F.index i b)) = k * ∑ j : Fin 3, g j := by
  calc
    (∑ i : Fin (3*k), g (F.index i b)) =
        ∑ i : Fin (3*k), ∑ j : Fin 3,
          if j = F.index i b then g j else 0 := by
            apply sum_congr rfl
            intro i _
            simp
    _ = ∑ j : Fin 3, ∑ i : Fin (3*k),
          if j = F.index i b then g j else 0 := sum_comm
    _ = ∑ j : Fin 3, k * g j := by
          apply sum_congr rfl
          intro j _
          have hj : (univ.filter fun i : Fin (3*k) => j = F.index i b).card = k := by
            rw [show (univ.filter fun i : Fin (3*k) => j = F.index i b) =
                univ.filter fun i => (d (b,j)).1 ∈ F.M i by
              ext i
              simp only [mem_filter, mem_univ, true_and]
              exact (F.unique i b j).symm]
            exact F.count (d (b,j)).1
          rw [← sum_filter]
          simp [hj]
    _ = k * ∑ j : Fin 3, g j := (mul_sum _ _ _).symm

theorem coin_average (hk : 0 < k) (f : Fin (3*k) → Bool → ℝ) :
    (∑ x : Draw E k, mass E k x * f x.1 x.2.1) =
      (∑ i : Fin (3*k), (f i false + f i true)) / (6*(k:ℝ)) := by
  rw [show (∑ x : Draw E k, mass E k x * f x.1 x.2.1) =
      (Fintype.card (Draw E k) : ℝ)⁻¹ *
        ∑ x : Draw E k, f x.1 x.2.1 by
    simp only [mass, mul_sum]]
  have hsum : (∑ x : Draw E k, f x.1 x.2.1) =
      Fintype.card (E → Bool) *
        ∑ i : Fin (3*k), (f i false + f i true) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_const,
      card_univ, nsmul_eq_mul]
    calc
      (∑ i, ((Fintype.card (E → Bool) : ℝ) * f i true +
          Fintype.card (E → Bool) * f i false)) =
          ∑ i, (Fintype.card (E → Bool) : ℝ) *
            (f i false + f i true) := by
              apply sum_congr rfl
              intro i _
              ring
      _ = _ := (mul_sum _ _ _).symm
  rw [hsum]
  have hcard : (Fintype.card (Draw E k) : ℝ) =
      6 * (k : ℝ) * Fintype.card (E → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hE : (Fintype.card (E → Bool) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem mass_total (hk : 0 < k) :
    ∑ x : Draw E k, mass E k x = 1 := by
  simp only [mass, sum_const, card_univ, nsmul_eq_mul]
  have h : (Fintype.card (Draw E k) : ℝ) ≠ 0 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    positivity
  field_simp

omit [Fintype B] in
theorem pick_average (F : Frame d s k) (hd : Distinct d)
    (bias : Bias B k) (b : B) (f : Menu → ℝ) :
    (∑ x : Draw E k, mass E k x * f (pick F bias b x)) =
      (∑ p : Menu, f p) / 12 := by
  let row : Fin 3 → ℝ := fun j =>
    ∑ q : Bool × Bool, f (j, q.1, q.2)
  have hports (i : Fin (3*k)) :
      (d (b, F.index i b + 1)).1 ≠ (d (b, F.index i b + 2)).1 := by
    have hne (p : Fin 3) : p + 1 ≠ p + 2 := by
      fin_cases p <;> decide
    intro he
    exact hne (F.index i b) (hd b he)
  have hlocal (i : Fin (3*k)) (c : Bool) :
      4 * (∑ r : E → Bool,
        f (pick F bias b (i, c, r))) =
        Fintype.card (E → Bool) * row (F.index i b) := by
    simpa only [pick, row] using
      sum_two_bits (hports i)
        (bias i c b (F.index i b + 1))
        (bias i c b (F.index i b + 2))
        (fun u v => f (F.index i b, u, v))
  have hdraw :
      4 * (∑ x : Draw E k, f (pick F bias b x)) =
        2 * Fintype.card (E → Bool) *
          ∑ i : Fin (3*k), row (F.index i b) := by
    rw [Fintype.sum_prod_type, mul_sum]
    calc
      (∑ i : Fin (3*k), 4 * ∑ y : Toss E,
          f (pick F bias b (i, y))) =
          ∑ i : Fin (3*k), 2 * Fintype.card (E → Bool) *
            row (F.index i b) := by
              apply sum_congr rfl
              intro i _
              rw [show (∑ y : Toss E, f (pick F bias b (i, y))) =
                  ∑ c : Bool, ∑ r : E → Bool,
                    f (pick F bias b (i, c, r)) by
                    exact Fintype.sum_prod_type _]
              rw [mul_sum]
              simp only [Fintype.sum_bool]
              rw [hlocal i true, hlocal i false]
              ring
      _ = _ := (mul_sum _ _ _).symm
  rw [index_sum F b row] at hdraw
  have hmenu : (∑ p : Menu, f p) = ∑ j : Fin 3, row j := by
    simp only [row, Fintype.sum_prod_type]
  rw [show (∑ x : Draw E k, mass E k x * f (pick F bias b x)) =
      (Fintype.card (Draw E k) : ℝ)⁻¹ *
        ∑ x : Draw E k, f (pick F bias b x) by
    simp only [mass, mul_sum]]
  rw [hmenu]
  have hcard : (Fintype.card (Draw E k) : ℝ) =
      6 * (k : ℝ) * Fintype.card (E → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt F.pos)
  have hE : (Fintype.card (E → Bool) : ℝ) ≠ 0 := by positivity
  rw [show (6 * (k : ℝ) * Fintype.card (E → Bool))⁻¹ *
      (∑ x : Draw E k, f (pick F bias b x)) =
      (∑ x : Draw E k, f (pick F bias b x)) /
        (6 * (k : ℝ) * Fintype.card (E → Bool)) by
          rw [div_eq_mul_inv]
          ring]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hk') hE)).2
  have heq : (∑ x : Draw E k, f (pick F bias b x)) * 12 =
      (∑ j : Fin 3, row j) *
        (6 * (k : ℝ) * Fintype.card (E → Bool)) := by
    nlinarith [hdraw]
  calc
    (∑ x : Draw E k, f (pick F bias b x)) =
        ((∑ x : Draw E k, f (pick F bias b x)) * 12) / 12 := by ring
    _ = ((∑ j : Fin 3, row j) *
        (6 * (k : ℝ) * Fintype.card (E → Bool))) / 12 := by rw [heq]
    _ = (∑ j : Fin 3, row j) / 12 *
        (6 * (k : ℝ) * Fintype.card (E → Bool)) := by ring

#print axioms pick_average
#print axioms mass_total
#print axioms coin_average
end
end RailBridge.Branch
