import SixPorts.Words

/-!
# Payoff sums over all draws

For a switch family `T`, a row `r` and a site `i`, the sums over all draws
`w : (V → Fin 3) × ↥(commonKernel d)` of the three payoffs have the correct value or sign.
-/

namespace RailBridge.Trail

noncomputable section

open scoped Classical

variable {L V K : Type} [AddCommGroup L] [Module (ZMod 2) L] [DecidableEq V]

namespace Switches

/-- A sum over all draws of a function of the free coordinates only. -/
theorem sum_fst_draw [Fintype V] [Fintype L] (d : V → L →ₗ[ZMod 2] ZMod 2)
    (F : (V → Fin 3) → ℝ) :
    ∑ w : (V → Fin 3) × ↥(commonKernel d), F w.1
      = (Fintype.card ↥(commonKernel d) : ℝ) * ∑ g : V → Fin 3, F g := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  show ∑ _b : ↥(commonKernel d), F g = (Fintype.card ↥(commonKernel d) : ℝ) * F g
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {x : L →ₗ[ZMod 2] (K → ZMod 2)} {d y : V → L →ₗ[ZMod 2] ZMod 2}
variable (T : Switches x d y)

/-- The payoff sum of the marked comparison: zero at an active site, and the payoff of
`d i r` at each draw at the other sites. -/
theorem sum_d_draw [Fintype V] [Fintype L] (r : L) (i : V) :
    ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (d i (T.draw r w))
      = if i ∈ T.active then 0
        else (Fintype.card ((V → Fin 3) × ↥(commonKernel d)) : ℝ) * zeroPay (d i r) := by
  have hd : ∀ w : (V → Fin 3) × ↥(commonKernel d),
      d i (T.draw r w) = d i (T.reset r w.1) := fun w => T.draw_d r w i
  simp only [hd]
  by_cases hi : i ∈ T.active
  · rw [if_pos hi]
    exact (sum_fst_draw d (fun g => zeroPay (d i (T.reset r g)))).trans
      (by simp only [T.sum_d_active r hi, mul_zero])
  · have h : ∀ w : (V → Fin 3) × ↥(commonKernel d), d i (T.reset r w.1) = d i r :=
      fun w => by rw [T.reset_d r w.1 i, if_neg hi]
    rw [if_neg hi]
    simp only [h]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The payoff sum of `y i`: at least the payoff of `y i r` at each draw if the site is
active and fixed, and nonnegative at the other sites. -/
theorem sum_y_draw [Fintype V] [Fintype L] (r : L) (i : V) :
    (if i ∈ T.active ∧ T.fixed i
      then (Fintype.card ((V → Fin 3) × ↥(commonKernel d)) : ℝ) * zeroPay (y i r)
      else 0)
      ≤ ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (y i (T.draw r w)) := by
  by_cases hi : i ∈ T.active
  · have hy : ∑ w : (V → Fin 3) × ↥(commonKernel d), zeroPay (y i (T.draw r w))
        = (Fintype.card ↥(commonKernel d) : ℝ)
          * ∑ g : V → Fin 3, zeroPay (y i (T.reset r g)) := by
      have h1 : ∀ w : (V → Fin 3) × ↥(commonKernel d),
          y i (T.draw r w) = y i (T.reset r w.1) := fun w => T.draw_y r w hi
      simp only [h1]
      exact sum_fst_draw d (fun g => zeroPay (y i (T.reset r g)))
    have hK : (0 : ℝ) ≤ (Fintype.card ↥(commonKernel d) : ℝ) := Nat.cast_nonneg _
    have h := T.sum_y_active r i
    by_cases hfix : T.fixed i
    · rw [if_pos hfix] at h
      rw [if_pos (And.intro hi hfix), hy, Fintype.card_prod, Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left h hK]
    · rw [if_neg hfix, mul_zero] at h
      rw [if_neg (show ¬(i ∈ T.active ∧ T.fixed i) from fun hc => hfix hc.2), hy]
      exact mul_nonneg hK h
  · rw [if_neg (show ¬(i ∈ T.active ∧ T.fixed i) from fun hc => hi hc.1)]
    exact T.sum_y_draw_nonneg r hi

/-- The payoff sum of `y i + d i` is nonnegative. -/
theorem sum_other_draw [Fintype V] [Fintype L] (r : L) (i : V) :
    0 ≤ ∑ w : (V → Fin 3) × ↥(commonKernel d),
      zeroPay (y i (T.draw r w) + d i (T.draw r w)) := by
  by_cases hi : i ∈ T.active
  · have h1 : ∀ w : (V → Fin 3) × ↥(commonKernel d),
        y i (T.draw r w) + d i (T.draw r w)
          = y i (T.reset r w.1) + d i (T.reset r w.1) := fun w => by
      rw [T.draw_y r w hi, T.draw_d r w i]
    have e := sum_fst_draw d (fun g => zeroPay (y i (T.reset r g) + d i (T.reset r g)))
    simp only [h1]
    exact le_of_le_of_eq
      (mul_nonneg (Nat.cast_nonneg _) (T.sum_other_active r hi)) e.symm
  · exact T.sum_other_draw_nonneg r hi

end Switches

end

end RailBridge.Trail

#print axioms RailBridge.Trail.Switches.sum_d_draw
#print axioms RailBridge.Trail.Switches.sum_y_draw
#print axioms RailBridge.Trail.Switches.sum_other_draw

/-!
# The mixture over all draws

A finite mixture of rows with a boundary law that is invariant under even shifts, and with
price zero for the selected mark at each site, gives a mixture with the same invariance,
price zero for each marked comparison and nonnegative prices for the two other comparisons.
-/

namespace RailBridge.Trail

noncomputable section

open scoped Classical

/-- The index type of the draws. -/
abbrev Draws {L V : Type} [AddCommGroup L] [Module (ZMod 2) L]
    (d : V → L →ₗ[ZMod 2] ZMod 2) : Type := (V → Fin 3) × ↥(commonKernel d)

theorem sum_mix {I W : Type} [Fintype I] [Fintype W] (μ : I → ℝ) (N : ℝ) (G : I → W → ℝ) :
    ∑ j : I × W, μ j.1 / N * G j.1 j.2 = (∑ i, μ i * ∑ w, G i w) / N := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ w, μ i / N * G i w = μ i * (∑ w, G i w) / N
  rw [← Finset.mul_sum]
  ring

theorem sum_mix_swap {I W : Type} [Fintype I] [Fintype W] (μ : I → ℝ) (N : ℝ)
    (G : I → W → ℝ) :
    ∑ j : I × W, μ j.1 / N * G j.1 j.2 = (∑ w, ∑ i, μ i * G i w) / N := by
  rw [sum_mix μ N G]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_weight {I W : Type} [Fintype I] [Fintype W] (μ : I → ℝ) (N : ℝ)
    (hN : N = (Fintype.card W : ℝ)) (h0 : N ≠ 0) :
    ∑ j : I × W, μ j.1 / N = ∑ i, μ i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ _w : W, μ i / N = μ i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
  calc N * (μ i / N) = μ i * (N / N) := by ring
    _ = μ i := by rw [div_self h0, mul_one]

theorem sum_pull {I : Type} [Fintype I] (μ a : I → ℝ) (N : ℝ) :
    ∑ i, μ i * (N * a i) = N * ∑ i, μ i * a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Switches

variable {L V : Type} [AddCommGroup L] [Module (ZMod 2) L] [DecidableEq V]
variable {x : L →ₗ[ZMod 2] (Fin 6 → ZMod 2)} {d y : V → L →ₗ[ZMod 2] ZMod 2}
variable (T : Switches x d y)

/-- The mixture over all draws keeps the shift invariance of the boundary law. It has
price zero for each marked comparison and nonnegative prices for the other two. -/
theorem exists_mixture [Fintype V] [Fintype L] {I : Type} [Fintype I] (μ : I → ℝ)
    (R : I → L) (hμ : ∀ i, 0 ≤ μ i) (htotal : ∑ i, μ i = 1)
    (hshift : ∀ z : Word 6, (∑ k, z k) = 0 → ∀ f : Word 6 → ℝ,
      (∑ i, μ i * f (x (R i) + z)) = ∑ i, μ i * f (x (R i)))
    (hprice : ∀ v, (∑ i, μ i *
      zeroPay ((if v ∈ T.active ∧ T.fixed v then y v else d v) (R i))) = 0) :
    ∃ (J : Type) (_ : Fintype J) (ν : J → ℝ) (S : J → L),
      (∀ j, 0 ≤ ν j) ∧ (∑ j, ν j = 1) ∧
      (∀ z : Word 6, (∑ k, z k) = 0 → ∀ f : Word 6 → ℝ,
        (∑ j, ν j * f (x (S j) + z)) = ∑ j, ν j * f (x (S j))) ∧
      ∀ v, (∑ j, ν j * zeroPay (d v (S j))) = 0 ∧
        0 ≤ (∑ j, ν j * zeroPay (y v (S j))) ∧
        0 ≤ ∑ j, ν j * zeroPay (y v (S j) + d v (S j)) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Fintype.card (Draws d) : ℝ) := ⟨_, rfl⟩
  haveI : Nonempty (Draws d) := ⟨(fun _ => 0, 0)⟩
  have hN : 0 < N := by
    rw [hNdef]
    exact Nat.cast_pos.2 Fintype.card_pos
  refine ⟨I × Draws d, inferInstance, fun j => μ j.1 / N, fun j => T.draw (R j.1) j.2,
    fun j => div_nonneg (hμ j.1) hN.le, (sum_weight μ N hNdef hN.ne').trans htotal, ?_, ?_⟩
  · intro z hz f
    have e1 : ∑ j : I × Draws d, μ j.1 / N * f (x (T.draw (R j.1) j.2) + z)
        = (∑ w : Draws d, ∑ i, μ i * f (x (T.draw (R i) w) + z)) / N :=
      sum_mix_swap μ N (fun i w => f (x (T.draw (R i) w) + z))
    have e2 : ∑ j : I × Draws d, μ j.1 / N * f (x (T.draw (R j.1) j.2))
        = (∑ w : Draws d, ∑ i, μ i * f (x (T.draw (R i) w))) / N :=
      sum_mix_swap μ N (fun i w => f (x (T.draw (R i) w)))
    have key : ∀ w : Draws d, ∑ i, μ i * f (x (T.draw (R i) w) + z)
        = ∑ i, μ i * f (x (T.draw (R i) w)) := by
      intro w
      have h := hshift z hz (fun u => f (u + x w.2.val))
      have a1 : ∀ i, f (x (T.draw (R i) w) + z) = f (x (R i) + z + x w.2.val) :=
        fun i => by rw [T.draw_boundary, add_right_comm]
      have a2 : ∀ i, f (x (T.draw (R i) w)) = f (x (R i) + x w.2.val) :=
        fun i => by rw [T.draw_boundary]
      simp only [a1, a2]
      exact h
    have num : ∑ w : Draws d, ∑ i, μ i * f (x (T.draw (R i) w) + z)
        = ∑ w : Draws d, ∑ i, μ i * f (x (T.draw (R i) w)) :=
      Finset.sum_congr rfl fun w _ => key w
    rw [num] at e1
    exact e1.trans e2.symm
  · intro v
    have pd : ∑ j : I × Draws d, μ j.1 / N * zeroPay (d v (T.draw (R j.1) j.2))
        = (∑ i, μ i * ∑ w : Draws d, zeroPay (d v (T.draw (R i) w))) / N :=
      sum_mix μ N (fun i w => zeroPay (d v (T.draw (R i) w)))
    have py : ∑ j : I × Draws d, μ j.1 / N * zeroPay (y v (T.draw (R j.1) j.2))
        = (∑ i, μ i * ∑ w : Draws d, zeroPay (y v (T.draw (R i) w))) / N :=
      sum_mix μ N (fun i w => zeroPay (y v (T.draw (R i) w)))
    have po : ∑ j : I × Draws d,
          μ j.1 / N * zeroPay (y v (T.draw (R j.1) j.2) + d v (T.draw (R j.1) j.2))
        = (∑ i, μ i * ∑ w : Draws d,
            zeroPay (y v (T.draw (R i) w) + d v (T.draw (R i) w))) / N :=
      sum_mix μ N (fun i w => zeroPay (y v (T.draw (R i) w) + d v (T.draw (R i) w)))
    have hdN : ∀ i, ∑ w : Draws d, zeroPay (d v (T.draw (R i) w))
        = if v ∈ T.active then 0 else N * zeroPay (d v (R i)) := fun i => by
      rw [hNdef]
      exact T.sum_d_draw (R i) v
    have hyN : ∀ i, (if v ∈ T.active ∧ T.fixed v then N * zeroPay (y v (R i)) else 0)
        ≤ ∑ w : Draws d, zeroPay (y v (T.draw (R i) w)) := fun i => by
      rw [hNdef]
      exact T.sum_y_draw (R i) v
    have hd0 : ∑ i, μ i * ∑ w : Draws d, zeroPay (d v (T.draw (R i) w)) = 0 := by
      simp only [hdN]
      by_cases hv : v ∈ T.active
      · simp only [if_pos hv, mul_zero, Finset.sum_const_zero]
      · have hp := hprice v
        rw [if_neg (show ¬(v ∈ T.active ∧ T.fixed v) from fun hc => hv hc.1)] at hp
        have hq : ∑ i, μ i * (N * zeroPay (d v (R i)))
            = N * ∑ i, μ i * zeroPay (d v (R i)) :=
          sum_pull μ (fun i => zeroPay (d v (R i))) N
        simp only [if_neg hv]
        rw [hq, hp, mul_zero]
    have hy0 : 0 ≤ ∑ i, μ i * ∑ w : Draws d, zeroPay (y v (T.draw (R i) w)) := by
      by_cases hc : v ∈ T.active ∧ T.fixed v
      · have hp := hprice v
        rw [if_pos hc] at hp
        have hq : ∑ i, μ i * (N * zeroPay (y v (R i)))
            = N * ∑ i, μ i * zeroPay (y v (R i)) :=
          sum_pull μ (fun i => zeroPay (y v (R i))) N
        have hle : ∑ i, μ i * (N * zeroPay (y v (R i)))
            ≤ ∑ i, μ i * ∑ w : Draws d, zeroPay (y v (T.draw (R i) w)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by have h := hyN i; rwa [if_pos hc] at h) (hμ i)
        rw [hq, hp, mul_zero] at hle
        exact hle
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i)
          (by have h := hyN i; rwa [if_neg hc] at h)
    have ho0 : 0 ≤ ∑ i, μ i * ∑ w : Draws d,
        zeroPay (y v (T.draw (R i) w) + d v (T.draw (R i) w)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (T.sum_other_draw (R i) v)
    exact ⟨pd.trans (by rw [hd0, zero_div]),
      le_of_le_of_eq (div_nonneg hy0 hN.le) py.symm,
      le_of_le_of_eq (div_nonneg ho0 hN.le) po.symm⟩

end Switches

end

end RailBridge.Trail

#print axioms RailBridge.Trail.Switches.exists_mixture

/-!
# The vertex law without a switch hypothesis

If each selection of one comparison for each site has a mixture with price zero, then one
mixture has price zero for each marked comparison and nonnegative prices for the two
other comparisons.

* `exists_normalized_switches` gives a family `z` with `z i = y i` or `z i = y i + d i`,
  and a switch family for `x`, `d` and `z`.
* The selection is `z v` at an active and fixed site, and `d v` at the other sites.
* `Switches.exists_mixture` gives the result for `z`. The two comparisons `z v` and
  `z v + d v` are the two comparisons `y v` and `y v + d v`, possibly exchanged.
-/

namespace RailBridge.Trail

noncomputable section

private theorem add_add_cancel_two : ∀ a b : ZMod 2, a = a + b + b := by decide

open scoped Classical

/-- A mixture with price zero for each marked comparison and nonnegative prices for the
two other comparisons.

`H` is the hypothesis of `exists_switch`. `Hlaw` gives, for each selection `e` of one
comparison for each site, a mixture with shift-invariant boundary law and price zero. -/
theorem exists_vertex_law {L V : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype L]
    [Fintype V] [DecidableEq V]
    (x : L →ₗ[ZMod 2] (Fin 6 → ZMod 2)) (d y : V → L →ₗ[ZMod 2] ZMod 2)
    (H : ∀ (a b : V → ZMod 2) (c : Fin 6 → ZMod 2),
      (∀ r : L, (∑ i, (a i * d i r + b i * y i r)) + ∑ j, c j * x r j = 0) →
        ∃ s : L, x s = c ∧ (∀ i, d i s = b i) ∧ ∀ i, y i s = a i)
    (Hlaw : ∀ e : V → L →ₗ[ZMod 2] ZMod 2,
      (∀ i, e i = d i ∨ e i = y i ∨ e i = y i + d i) →
      ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ) (R : I → L),
        (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i = 1) ∧
        (∀ z : Word 6, (∑ k, z k) = 0 → ∀ f : Word 6 → ℝ,
          (∑ i, μ i * f (x (R i) + z)) = ∑ i, μ i * f (x (R i))) ∧
        ∀ v, (∑ i, μ i * zeroPay (e v (R i))) = 0) :
    ∃ (J : Type) (_ : Fintype J) (ν : J → ℝ) (S : J → L),
      (∀ j, 0 ≤ ν j) ∧ (∑ j, ν j = 1) ∧
      (∀ z : Word 6, (∑ k, z k) = 0 → ∀ f : Word 6 → ℝ,
        (∑ j, ν j * f (x (S j) + z)) = ∑ j, ν j * f (x (S j))) ∧
      ∀ v, (∑ j, ν j * zeroPay (d v (S j))) = 0 ∧
        0 ≤ (∑ j, ν j * zeroPay (y v (S j))) ∧
        0 ≤ ∑ j, ν j * zeroPay (y v (S j) + d v (S j)) := by
  obtain ⟨z, hz, ⟨T⟩⟩ := exists_normalized_switches x d y H
  have he : ∀ i, (if i ∈ T.active ∧ T.fixed i then z i else d i) = d i ∨
      (if i ∈ T.active ∧ T.fixed i then z i else d i) = y i ∨
      (if i ∈ T.active ∧ T.fixed i then z i else d i) = y i + d i := by
    intro i
    by_cases hc : i ∈ T.active ∧ T.fixed i
    · rw [if_pos hc]
      rcases hz i with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rw [if_neg hc]
      exact Or.inl rfl
  obtain ⟨I, hI, μ, R, hμ, htotal, hshift, hp⟩ :=
    Hlaw (fun i => if i ∈ T.active ∧ T.fixed i then z i else d i) he
  have hprice : ∀ v, (∑ i, μ i *
      zeroPay ((if v ∈ T.active ∧ T.fixed v then z v else d v) (R i))) = 0 := by
    intro v
    have h := hp v
    by_cases hc : v ∈ T.active ∧ T.fixed v
    · simp only [if_pos hc] at h ⊢
      exact h
    · simp only [if_neg hc] at h ⊢
      exact h
  obtain ⟨J, hJ, ν, S, hν, hνtotal, hνshift, hνprice⟩ :=
    T.exists_mixture μ R hμ htotal hshift hprice
  refine ⟨J, hJ, ν, S, hν, hνtotal, hνshift, ?_⟩
  intro v
  obtain ⟨h1, h2, h3⟩ := hνprice v
  rcases hz v with h | h
  · rw [h] at h2 h3
    exact ⟨h1, h2, h3⟩
  · have hy : ∀ r, y v r = z v r + d v r := by
      intro r
      rw [h, LinearMap.add_apply]
      exact add_add_cancel_two _ _
    have ho : ∀ r, y v r + d v r = z v r := by
      intro r
      rw [h, LinearMap.add_apply]
    refine ⟨h1, ?_, ?_⟩
    · simp only [hy]
      exact h3
    · simp only [ho]
      exact h2

end

end RailBridge.Trail

#print axioms RailBridge.Trail.exists_vertex_law
