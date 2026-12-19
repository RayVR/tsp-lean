import PentTree

/-!
# Cut price of the expanded graph

The replacement changes the cut price by half the difference between the tree cost and the pentagon cost.
-/

namespace SquareAxes

open Finset FractionalCuts Pent

variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

open TourCertificate

private lemma fee_eq_side {W : Type} (h : W → Bool) (a b : W) :
    fee h a b = (side (h a) (h b) : ℝ) := by
  by_cases hab : h a = h b <;> simp [fee, side, hab]

private lemma sum_fee_edgeUse {W : Type} [Fintype W] [DecidableEq W]
    (h : W → Bool) (a b : W) :
    (∑ u : W, ∑ w : W, fee h u w * (edgeUse a b u w : ℝ)) =
      2 * (side (h a) (h b) : ℝ) := by
  simp [edgeUse, ite_and, mul_add, sum_add_distrib, fee_symm h b a]
  rw [fee_eq_side]
  ring

private lemma sum_removed (p : Fin 5 → V) (g : V → Bool) :
    (∑ u : V, ∑ w : V, fee g u w * ((removed p u w : ℝ) / 2)) =
      (side (g (p 1)) (g (p 2)) : ℝ) +
      (side (g (p 2)) (g (p 3)) : ℝ) +
      (side (g (p 4)) (g (p 0)) : ℝ) := by
  simp only [removed, Nat.cast_add, add_div, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  rw [sum_fee_edgeUse, sum_fee_edgeUse, sum_fee_edgeUse]
  ring

private lemma sum_inner (d : Fin 4 → Bool) :
    (∑ i : Fin 4, ∑ j : Fin 4, fee d i j * ((Pent.inner i j : ℝ) / 2)) =
      2 * (side (d 0) (d 1) : ℝ) +
      (side (d 1) (d 2) : ℝ) +
      2 * (side (d 2) (d 3) : ℝ) := by
  simp only [Pent.inner, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    add_div, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  have hmul (a b : Fin 4) :
      (∑ i : Fin 4, ∑ j : Fin 4, fee d i j * (2 * (edgeUse a b i j : ℝ))) =
        2 * (∑ i : Fin 4, ∑ j : Fin 4, fee d i j * (edgeUse a b i j : ℝ)) := by
    simp_rw [mul_left_comm (fee d _ _) 2, ← mul_sum]
  rw [hmul 0 1, hmul 2 3, sum_fee_edgeUse, sum_fee_edgeUse, sum_fee_edgeUse]
  ring

private lemma sum_spoke_at (p : Fin 5 → V) (f : V ⊕ Fin 4 → Bool) (i : Fin 4) :
    (∑ u : V, fee f (.inl u) (.inr i) * (spoke p u i : ℝ)) =
      ![(side (f (.inl (p 0))) (f (.inr 0)) : ℝ) + (side (f (.inl (p 1))) (f (.inr 0)) : ℝ),
        (side (f (.inl (p 2))) (f (.inr 1)) : ℝ),
        (side (f (.inl (p 2))) (f (.inr 2)) : ℝ),
        (side (f (.inl (p 3))) (f (.inr 3)) : ℝ) + (side (f (.inl (p 4))) (f (.inr 3)) : ℝ)] i := by
  fin_cases i <;>
    simp [spoke, mul_add, sum_add_distrib, mul_ite, fee_eq_side]

theorem Pent.price_expand (p : Fin 5 → V) (x : V → V → ℝ) (f : V ⊕ Fin 4 → Bool) :
    price (expand p x) f =
      price x (fun u => f (.inl u)) +
        ((tree (fun i => f (.inl (p i))) (fun i => f (.inr i)) : ℝ) -
         (cost (fun i => f (.inl (p i))) : ℝ)) / 2 := by
  let g : V → Bool := fun u => f (.inl u)
  let d : Fin 4 → Bool := fun i => f (.inr i)
  change (1 / 2 : ℝ) * ∑ a : V ⊕ Fin 4, ∑ c : V ⊕ Fin 4, fee f a c * expand p x a c =
    (1 / 2 : ℝ) * (∑ u : V, ∑ w : V, fee g u w * x u w) +
      ((tree (fun i => g (p i)) d : ℝ) - (cost (fun i => g (p i)) : ℝ)) / 2
  have hsplit :
      (∑ a : V ⊕ Fin 4, ∑ c : V ⊕ Fin 4, fee f a c * expand p x a c) =
        (∑ u : V, ∑ w : V, fee g u w * x u w) -
        (∑ u : V, ∑ w : V, fee g u w * ((removed p u w : ℝ) / 2)) +
        2 * (∑ i : Fin 4, (∑ u : V, fee f (.inl u) (.inr i) * (spoke p u i : ℝ)) / 2) +
        (∑ i : Fin 4, ∑ j : Fin 4, fee d i j * ((Pent.inner i j : ℝ) / 2)) := by
    simp only [Fintype.sum_sum_type, expand, sum_add_distrib, mul_sub, sum_sub_distrib]
    have hlr :
        (∑ u : V, ∑ i : Fin 4, fee f (.inl u) (.inr i) * ((spoke p u i : ℝ) / 2)) =
          ∑ i : Fin 4, (∑ u : V, fee f (.inl u) (.inr i) * (spoke p u i : ℝ)) / 2 := by
      rw [sum_comm]
      simp_rw [← mul_div_assoc, ← sum_div]
    have hrl :
        (∑ i : Fin 4, ∑ u : V, fee f (.inr i) (.inl u) * ((spoke p u i : ℝ) / 2)) =
          ∑ i : Fin 4, (∑ u : V, fee f (.inl u) (.inr i) * (spoke p u i : ℝ)) / 2 := by
      simp_rw [fee_symm f (.inr _) (.inl _), ← mul_div_assoc, ← sum_div]
    rw [hlr, hrl]
    dsimp only [g, d, fee]
    ring
  rw [hsplit, sum_removed p g, sum_inner d]
  simp_rw [sum_spoke_at p f]
  rw [Fin.sum_univ_four, cost_eq]
  simp only [tree, triple, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [side_symm (d 0) (g (p 0)), side_symm (d 1) (g (p 2)),
    side_symm (d 2) (d 1), side_symm (d 3) (g (p 3))]
  dsimp only [g, d]
  ring

#print axioms Pent.price_expand

end SquareAxes
