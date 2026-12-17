import CountDescent
import ConditionalAT
import ProjectionCharge

/-!
# Order bound for directed projections

The variables are directed arcs on copies of the base cities.
Each positive branch fixes one more arc between distinct base cities.
At depth `H` the base optimum is a lower bound on the cost of the selected arcs.
-/

namespace DirectedGap
open Finset Localizing TSPRealTours

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nontrivial V] {R : ℕ} {y : Finset (W × W) → ℝ}

private theorem directed_mass (hy : DirectedSOS (R+1) y) :
    FixedMass (2*R+1) (Fintype.card W) y := by
  intro U hU
  rw [Fintype.sum_prod_type]
  simp only [(fun u => (hy.degree U (by omega) u).2.1),
    sum_const,card_univ,nsmul_eq_mul]

/-- At a leaf the selected arcs alone suffice. At other nodes a count penalty suffices. -/
private theorem projection_bound (hy : DirectedSOS (R+1) y)
    (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (h0 : ∀ u, c u u = 0)
    (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (C : ℝ) (hC : 0 ≤ C) (hopt : ∀ a l, IsTour a l → C ≤ pathCost c a l a)
    (S : Finset (W × W)) (hs : S ⊆ univ.filter (fun e => p e.1 ≠ p e.2))
    (d : ℕ) (hd : d + S.card ≤ R) (b : ℝ) (hb : b = C ∨ b = 0 ∧ C ≤ S.card) :
    let n := (Fintype.card W : ℝ)
    let D := univ.filter (fun e : W × W => p e.1 ≠ p e.2) \ S
    let f := fun e : W × W => c (p e.1) (p e.2)
    let A := linearResidual y (-C) univ f
    PSD d ((fun U => A (S ∪ U)) + (b*n) • countOp D n⁻¹ (fun U => y (S ∪ U))) := by
  intro n D f A I _ U w hU
  let Y := fun Z => y (S ∪ Z)
  let g := fun (e : W × W) Z => y (insert e (S ∪ Z))
  let Q := quad U w
  let x := fun u v => Q (g (u,v))
  let q := Q Y
  have hx : ATbal q x ∧ ∀ e ∈ S, x e.1 e.2 = q := by
    have ht := conditional_at hy S (by omega : d + S.card + 1 ≤ R+1) U w hU
    exact ⟨ht.1,ht.2.2.2⟩
  have hprice : C * q ≤ (∑ e, f e * Q (g e)) + b * ∑ e ∈ D, Q (g e) := by
    rcases hb with rfl | ⟨rfl,hbig⟩
    · exact projection_charge p hp c h0 h1 htri _ hC hopt q x hx.1 S hs hx.2
    rw [zero_mul,add_zero]
    calc
      _ ≤ (S.card : ℝ) * q := mul_le_mul_of_nonneg_right hbig hx.1.nonneg_q
      _ = ∑ _e ∈ S, q := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ e ∈ S, f e * Q (g e) := by
        refine sum_le_sum fun e he => ?_
        have hf : 1 ≤ f e := h1 _ _ (mem_filter.mp (hs he)).2
        change q ≤ f e * x e.1 e.2
        rw [hx.2 e he]
        exact le_mul_of_one_le_left hx.1.nonneg_q hf
      _ ≤ ∑ e, f e * Q (g e) := by
        refine sum_le_univ_sum_of_nonneg fun e => mul_nonneg ?_ (hx.1.box e.1 e.2).1
        unfold f
        obtain h|h := eq_or_ne (p e.1) (p e.2)
        · rw [h,h0]
        exact zero_le_one.trans (h1 _ _ h)
  have hE : (fun Z => A (S ∪ Z)) = (-C) • Y + ∑ e, f e • g e := by
    ext Z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply,A,linearResidual,Y,g]
  have hD : countOp D n⁻¹ Y = n⁻¹ • ∑ e ∈ D, g e := by
    ext Z
    simp only [countOp_apply,Y,union_insert,Pi.smul_apply,smul_eq_mul,sum_apply,g]
  have hn : n ≠ 0 := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨u,_⟩ := hp v
    letI : Nonempty W := ⟨u⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change 0 ≤ Q ((fun Z => A (S ∪ Z)) + (b*n) • countOp D n⁻¹ Y)
  rw [hE,hD,smul_smul,mul_inv_cancel_right₀ hn]
  simp only [map_add,map_sum,map_smul,smul_eq_mul]
  unfold q at hprice
  linarith only [hprice]

/-- Arbitrary directed sum-of-squares moments approach the base optimum at a quadratic rate. -/
theorem projected_order (hy : DirectedSOS (R+1) y)
    (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (h0 : ∀ u, c u u = 0)
    (h1 : ∀ u v, u ≠ v → 1 ≤ c u v)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (C : ℝ) (hC : 0 ≤ C) (hopt : ∀ a l, IsTour a l → C ≤ pathCost c a l a)
    (H m : ℕ) (hH : C ≤ H) (hR : H*(m+2) ≤ R) :
    C ≤ (∑ u, ∑ v, c (p u) (p v) * y {(u,v)}) +
      (H:ℝ) * (C * (Fintype.card W : ℝ) / (2*(m:ℝ)+1)^2) := by
  let T := univ.filter fun e : W × W => p e.1 ≠ p e.2
  let f := fun e : W × W => c (p e.1) (p e.2)
  let A := linearResidual y (-C) univ f
  have hn : 0 < (Fintype.card W : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := V)).trans_le (Fintype.card_le_of_surjective p hp)
  have hm := directed_mass hy
  have hm' : FixedMass (2*R) (Fintype.card W) y := fun U hU => hm U (by omega)
  have hf := projection_bound hy p hp c h0 h1 htri C hC hopt
  have hh := count_descent hn (mul_nonneg hC hn.le) T A y
    (psd_mono (Nat.le_succ R) hy.psd) (hm.residual _ _ _) hm'
    (fun S hs hcard d hd => by
      have hs' : C ≤ S.card := hH.trans (by exact_mod_cast hcard)
      simpa [A,f] using hf S hs d hd 0 (Or.inr ⟨rfl,hs'⟩))
    (fun S hs d hd => hf S hs d hd _ (Or.inl rfl)) hR
  have hz := psd_nonneg hh (S := ∅) (Nat.zero_le _)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,linearResidual,hy.normalized,
    mul_one,insert_empty_eq,Fintype.sum_prod_type,f] at hz
  linarith only [hz]

#print axioms projected_order

end DirectedGap
