import DirectedNetwork
import BlockFlux

/-!
The flux along the two rows has opposite signs.
Each inner block adds its own flux on the restriction of the same cut.
-/

namespace DirectedGap

variable {V E : Type} {r : ℕ}

theorem rows_flux (pin : Fin r → Bool → V) (w : Step r → ℕ) (x : Ends V → Bool) :
    flux (rows pin) w x =
      pathFlux (fun j => w (false,j)) (if x (.inl false) then 1 else 0)
        (if x (.inl true) then 1 else 0) (fun i => if x (.inr (pin i false)) then 1 else 0) -
      pathFlux (fun j => w (true,j)) (if x (.inl false) then 1 else 0)
        (if x (.inl true) then 1 else 0) (fun i => if x (.inr (pin i true)) then 1 else 0) := by
  let X : Ends V → ℤ := fun v => if x v then 1 else 0
  have hl (b : Bool) (j : Fin (r+1)) :
      X ((Fin.cons (.inl false) (fun i => .inr (pin i b)) : Fin (r+1) → Ends V) j) =
      (Fin.cons (X (.inl false)) (fun i => X (.inr (pin i b))) : Fin (r+1) → ℤ) j := by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  have hr (b : Bool) (j : Fin (r+1)) :
      X ((Fin.snoc (fun i => .inr (pin i b)) (.inl true) : Fin (r+1) → Ends V) j) =
      (Fin.snoc (fun i => X (.inr (pin i b))) (X (.inl true)) : Fin (r+1) → ℤ) j := by
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  change (∑ e, (w e : ℤ) * (X (rows pin e).1 - X (rows pin e).2)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, sub_eq_add_neg]
  unfold pathFlux
  rw [← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rows, orient, Bool.false_eq_true, ↓reduceIte, hl, hr]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rows, orient, ↓reduceIte, hl, hr, ← mul_neg, neg_sub]
    rfl

variable [Fintype E]

theorem block_flux (g : E → Ends V × Ends V) (w : Bundle r E → ℕ)
    (x : Ends (Children r V) → Bool) :
    flux (block g) w x =
      pathFlux (fun j => w (.inl (false,j))) (if x (.inl false) then 1 else 0)
        (if x (.inl true) then 1 else 0) (fun i => if x (.inr (i,.inl false)) then 1 else 0) -
      pathFlux (fun j => w (.inl (true,j))) (if x (.inl false) then 1 else 0)
        (if x (.inl true) then 1 else 0) (fun i => if x (.inr (i,.inl true)) then 1 else 0) +
      ∑ i, flux g (fun e => w (.inr (i,e))) (fun v => x (.inr (i,v))) := by
  rw [← rows_flux (fun (i : Fin r) b => ((i,Sum.inl b) : Children r V))
    (fun e => w (.inl e)) x]
  unfold flux
  rw [Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  rfl

theorem ring_flux [NeZero r] (g : E → Ends V × Ends V) (w : TopBundle r E → ℕ)
    (x : Children r V → Bool) :
    flux (ring g) w x =
      (∑ j, (w (.inl (false,j)) : ℤ) *
        ((if x (j,.inl false) then 1 else 0) - (if x (j+1,.inl false) then 1 else 0))) -
      (∑ j, (w (.inl (true,j)) : ℤ) *
        ((if x (j,.inl true) then 1 else 0) - (if x (j+1,.inl true) then 1 else 0))) +
      ∑ i, flux g (fun e => w (.inr (i,e))) (fun v => x (i,v)) := by
  unfold flux
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    simp only [ring, orient, Bool.false_eq_true, ↓reduceIte, ← mul_neg, neg_sub]
  · rw [Fintype.sum_prod_type]
    rfl

#print axioms rows_flux
#print axioms block_flux
#print axioms ring_flux

end DirectedGap
