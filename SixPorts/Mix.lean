import SixPorts.Words

namespace RailBridge.Trail

/-- A sum on a product type is a double sum, with the second factor as the outer index. -/
theorem sum_prod_swap {I β : Type} [Fintype I] [Fintype β] (F : I → β → ℝ) :
    ∑ p : I × β, F p.1 p.2 = ∑ k, ∑ i, F i k := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The uniform weight `c` on the second factor does not change a sum on the first factor. -/
theorem sum_prod_const {I β : Type} [Fintype I] [Fintype β] (c : ℝ)
    (hc : (Fintype.card β : ℝ) * c = 1) (a : I → ℝ) :
    ∑ p : I × β, c * a p.1 = ∑ i, a i := by
  have e : ∑ p : I × β, c * a p.1 = ∑ _k : β, ∑ i, c * a i :=
    sum_prod_swap fun i _ => c * a i
  rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc, hc,
    one_mul]

/-- Two sums on a product type are equal if their inner sums agree after a permutation of the
second factor. -/
theorem sum_prod_equiv {I β : Type} [Fintype I] [Fintype β] (e : β ≃ β) (F G : I → β → ℝ)
    (h : ∀ k, ∑ i, F i k = ∑ i, G i (e k)) :
    ∑ p : I × β, F p.1 p.2 = ∑ p : I × β, G p.1 p.2 := by
  rw [sum_prod_swap F, sum_prod_swap G]
  exact Fintype.sum_equiv e (fun k => ∑ i, F i k) (fun k => ∑ i, G i k) h

/-- A mixture with invariance for three pivot positions gives a mixture with full invariance.

The input mixture `μ`, `R` has marked price zero at each `v`. Its boundary law does not change
by a translation with `place t w` for an even word `w`. Each even word is `place t w + x k`
with `k` in the common kernel. The new mixture adds a uniformly random row `k` of the common
kernel to `R i`. Its boundary law does not change by a translation with an even word, and its
marked price is zero at each `v`, because `d v (R i + k) = d v (R i)`. -/
theorem exists_uniform_mixture {L V : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype L]
    [Fintype V] {I : Type} [Fintype I]
    (x : L →ₗ[ZMod 2] (Fin 6 → ZMod 2)) (d : V → L →ₗ[ZMod 2] ZMod 2) (t : Fin 3 ↪ Fin 6)
    (μ : I → ℝ) (R : I → L) (hμ : ∀ i, 0 ≤ μ i) (htotal : ∑ i, μ i = 1)
    (hprice : ∀ v, ∑ i, μ i * zeroPay (d v (R i)) = 0)
    (hsmall : ∀ w : Word 3, (∑ j, w j) = 0 → ∀ f : Word 6 → ℝ,
      (∑ i, μ i * f (x (R i) + place t w)) = ∑ i, μ i * f (x (R i)))
    (hspan : ∀ z : Word 6, (∑ i, z i) = 0 →
      ∃ (w : Word 3) (k : ↥(commonKernel d)), (∑ i, w i) = 0 ∧ z = place t w + x k.val) :
    ∃ (J : Type) (_ : Fintype J) (ν : J → ℝ) (S : J → L),
      (∀ j, 0 ≤ ν j) ∧ (∑ j, ν j = 1) ∧
      (∀ (z : Word 6), (∑ i, z i) = 0 → ∀ f : Word 6 → ℝ,
        (∑ j, ν j * f (x (S j) + z)) = ∑ j, ν j * f (x (S j))) ∧
      ∀ v, ∑ j, ν j * zeroPay (d v (S j)) = 0 := by
  haveI : Fintype ↥(commonKernel d) := Fintype.ofFinite _
  -- `c` is the uniform weight on the common kernel.
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℝ, 0 ≤ c ∧ (Fintype.card ↥(commonKernel d) : ℝ) * c = 1 :=
    ⟨(Fintype.card ↥(commonKernel d) : ℝ)⁻¹, inv_nonneg.2 (Nat.cast_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)⟩
  refine ⟨I × ↥(commonKernel d), inferInstance, fun p => c * μ p.1,
    fun p => R p.1 + (p.2 : L), fun p => mul_nonneg hc0 (hμ p.1), ?_, ?_, ?_⟩
  · -- The total weight is 1.
    show ∑ p : I × ↥(commonKernel d), c * μ p.1 = 1
    exact (sum_prod_const c hc1 μ).trans htotal
  · -- Invariance: write `z = place t w + x k0` and move `k0` into the uniform row.
    intro z hz f
    obtain ⟨w, k0, hw, rfl⟩ := hspan z hz
    show ∑ p : I × ↥(commonKernel d),
        c * μ p.1 * f (x (R p.1 + (p.2 : L)) + (place t w + x k0.val)) =
      ∑ p : I × ↥(commonKernel d), c * μ p.1 * f (x (R p.1 + (p.2 : L)))
    refine sum_prod_equiv (Equiv.addRight k0)
      (fun i k => c * μ i * f (x (R i + (k : L)) + (place t w + x k0.val)))
      (fun i k => c * μ i * f (x (R i + (k : L)))) fun k => ?_
    have h1 := hsmall w hw (fun u => c * f (u + x (k : L) + x k0.val))
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (h1.trans (Finset.sum_congr rfl fun i _ => ?_))
    · show c * μ i * f (x (R i + (k : L)) + (place t w + x k0.val)) =
        μ i * (c * f (x (R i) + place t w + x (k : L) + x k0.val))
      have e1 : x (R i + (k : L)) + (place t w + x k0.val) =
          x (R i) + place t w + x (k : L) + x k0.val := by
        rw [x.map_add]
        abel
      rw [e1]
      ring
    · show μ i * (c * f (x (R i) + x (k : L) + x k0.val)) =
        c * μ i * f (x (R i + ((k + k0 : ↥(commonKernel d)) : L)))
      have e2 : x (R i + ((k + k0 : ↥(commonKernel d)) : L)) =
          x (R i) + x (k : L) + x k0.val := by
        rw [Submodule.coe_add, x.map_add, x.map_add]
        abel
      rw [e2]
      ring
  · -- The marked price does not change, because `d v` is zero on the common kernel.
    intro v
    show ∑ p : I × ↥(commonKernel d), c * μ p.1 * zeroPay (d v (R p.1 + (p.2 : L))) = 0
    have e : ∑ p : I × ↥(commonKernel d), c * μ p.1 * zeroPay (d v (R p.1 + (p.2 : L))) =
        ∑ p : I × ↥(commonKernel d), c * (μ p.1 * zeroPay (d v (R p.1))) :=
      Finset.sum_congr rfl fun p _ => by
        rw [(d v).map_add, mem_commonKernel.1 p.2.2 v, add_zero, mul_assoc]
    exact e.trans
      ((sum_prod_const c hc1 fun i => μ i * zeroPay (d v (R i))).trans (hprice v))

#print axioms sum_prod_swap
#print axioms sum_prod_const
#print axioms sum_prod_equiv
#print axioms exists_uniform_mixture

end RailBridge.Trail

namespace RailBridge.Trail

/-- A word of length 3 is the vector of its three letters. -/
theorem word3_eta (u : Word 3) : u = ![u 0, u 1, u 2] := by
  funext k
  fin_cases k <;> rfl

/-- The sum of two words of length 3, letter by letter. -/
theorem word3_add (a b c a' b' c' : ZMod 2) :
    (![a, b, c] : Word 3) + ![a', b', c'] = ![a + a', b + b', c + c'] := by
  funext k
  fin_cases k <;> rfl

/-- The value of `f` at an even word of length 3, as a combination of the four values of `f`
at the even words. The coefficients are affine in the three values of `zeroPay`. -/
theorem spoke_point (f : Word 3 → ℝ) (a b c : ZMod 2) (h : a + b + c = 0) :
    f ![a, b, c] =
      f ![0, 0, 0] * ((zeroPay a + zeroPay b + zeroPay c) / 6) +
      f ![0, 1, 1] * (1 / 3 + (zeroPay a - zeroPay b - zeroPay c) / 6) +
      f ![1, 0, 1] * (1 / 3 + (-zeroPay a + zeroPay b - zeroPay c) / 6) +
      f ![1, 1, 0] * (1 / 3 + (-zeroPay a - zeroPay b + zeroPay c) / 6) := by
  have hz : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  -- Eight cases. An odd word contradicts `h`. An even word gives a numeric identity.
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> rcases hz c with rfl | rfl <;>
    first
    | exact absurd h (by decide)
    | (simp only [zeroPay_zero, zeroPay_one]; ring)

/-- The translation by an even word permutes the four even words of length 3. -/
theorem spoke_perm (f : Word 3 → ℝ) (a b c : ZMod 2) (h : a + b + c = 0) :
    f ![a, b, c] +
      (f ((![0, 1, 1] : Word 3) + ![a, b, c]) + f ((![1, 0, 1] : Word 3) + ![a, b, c]) +
        f ((![1, 1, 0] : Word 3) + ![a, b, c])) =
      f ![0, 0, 0] + (f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) := by
  have hz : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> rcases hz c with rfl | rfl <;>
    first
    | exact absurd h (by decide)
    | (simp only [word3_add, add_zero, zero_add, h11] <;> ring)

/-- The three-spoke probability calculation.

Let `μ` have total 1, let each `s i` be an even word of length 3, and let the price
`∑ i, μ i * zeroPay (s i k)` be zero at each position `k`. Then the law of `s` is uniform on
the three even words that are not zero. -/
theorem three_spoke_average {I : Type*} [Fintype I] (μ : I → ℝ) (s : I → Word 3)
    (htotal : ∑ i, μ i = 1) (hs : ∀ i, ∑ k, s i k = 0)
    (hzp : ∀ k, ∑ i, μ i * zeroPay (s i k) = 0) (f : Word 3 → ℝ) :
    ∑ i, μ i * f (s i) = (f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) / 3 := by
  -- Each term is a combination of `μ i` and the three price terms.
  have e : ∀ i, μ i * f (s i) =
      (f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) / 3 * μ i +
      (f ![0, 0, 0] + f ![0, 1, 1] - f ![1, 0, 1] - f ![1, 1, 0]) / 6 *
        (μ i * zeroPay (s i 0)) +
      (f ![0, 0, 0] - f ![0, 1, 1] + f ![1, 0, 1] - f ![1, 1, 0]) / 6 *
        (μ i * zeroPay (s i 1)) +
      (f ![0, 0, 0] - f ![0, 1, 1] - f ![1, 0, 1] + f ![1, 1, 0]) / 6 *
        (μ i * zeroPay (s i 2)) := by
    intro i
    have key : f (s i) = f ![s i 0, s i 1, s i 2] := congrArg f (word3_eta (s i))
    have pt := spoke_point f (s i 0) (s i 1) (s i 2)
      ((Fin.sum_univ_three (s i)).symm.trans (hs i))
    linear_combination (μ i) * key + (μ i) * pt
  -- The total is 1 and the three prices are zero.
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, htotal, hzp 0, hzp 1, hzp 2]
  ring

/-- The three-spoke law with the weight of `f 0` does not change by an even translation.

For each even word `w` of length 3,
`f w + 3 * ∑ i, μ i * f (s i + w) = f 0 + 3 * ∑ i, μ i * f (s i)`. The two sides are the sum
of `f` on the four even words. -/
theorem three_spoke_shift {I : Type*} [Fintype I] (μ : I → ℝ) (s : I → Word 3)
    (htotal : ∑ i, μ i = 1) (hs : ∀ i, ∑ k, s i k = 0)
    (hzp : ∀ k, ∑ i, μ i * zeroPay (s i k) = 0) (f : Word 3 → ℝ)
    (w : Word 3) (hw : ∑ k, w k = 0) :
    f w + 3 * ∑ i, μ i * f (s i + w) = f 0 + 3 * ∑ i, μ i * f (s i) := by
  have h1 := three_spoke_average μ s htotal hs hzp f
  have h2 : ∑ i, μ i * f (s i + w) =
      (f ((![0, 1, 1] : Word 3) + w) + f ((![1, 0, 1] : Word 3) + w) +
        f ((![1, 1, 0] : Word 3) + w)) / 3 :=
    three_spoke_average μ s htotal hs hzp fun u => f (u + w)
  -- The translation by `w` permutes the four even words.
  have hp : f w +
      (f ((![0, 1, 1] : Word 3) + w) + f ((![1, 0, 1] : Word 3) + w) +
        f ((![1, 1, 0] : Word 3) + w)) =
      f ![0, 0, 0] + (f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) := by
    have h := spoke_perm f (w 0) (w 1) (w 2) ((Fin.sum_univ_three w).symm.trans hw)
    rwa [← word3_eta w] at h
  have h0 : (![0, 0, 0] : Word 3) = 0 := by
    funext k
    fin_cases k <;> rfl
  rw [h0] at hp
  rw [h1, h2]
  linear_combination hp

#print axioms spoke_point
#print axioms spoke_perm
#print axioms three_spoke_average
#print axioms three_spoke_shift

end RailBridge.Trail

namespace RailBridge.Trail

/-- Two mixtures with marked price zero give a mixture with full invariance.

The first mixture `μ`, `R` has boundary word zero. The second mixture `ν`, `S` has the boundary
word `place t (s j)`, where each `s j` is an even word of length 3 with price zero at each
position. The combined mixture on `I ⊕ J` has the weights `μ i / 4` and `3 * ν j / 4`. By the
three-spoke calculation, its boundary law does not change by a translation with `place t w`
for an even word `w`. Then `exists_uniform_mixture` gives the full invariance. -/
theorem exists_combined_mixture {L V : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype L]
    [Fintype V] {I J : Type} [Fintype I] [Fintype J]
    (x : L →ₗ[ZMod 2] (Fin 6 → ZMod 2)) (d : V → L →ₗ[ZMod 2] ZMod 2) (t : Fin 3 ↪ Fin 6)
    (μ : I → ℝ) (R : I → L) (hμ : ∀ i, 0 ≤ μ i) (htotal : ∑ i, μ i = 1)
    (hprice : ∀ v, ∑ i, μ i * zeroPay (d v (R i)) = 0) (hzero : ∀ i, x (R i) = 0)
    (ν : J → ℝ) (S : J → L) (hν : ∀ j, 0 ≤ ν j) (htotal' : ∑ j, ν j = 1)
    (hprice' : ∀ v, ∑ j, ν j * zeroPay (d v (S j)) = 0)
    (s : J → Word 3) (hs : ∀ j, (∑ k, s j k) = 0)
    (hpay : ∀ k, (∑ j, ν j * zeroPay (s j k)) = 0)
    (hplace : ∀ j, x (S j) = place t (s j))
    (hspan : ∀ z : Word 6, (∑ i, z i) = 0 →
      ∃ (w : Word 3) (k : ↥(commonKernel d)), (∑ i, w i = 0) ∧ z = place t w + x k.val) :
    ∃ (J' : Type) (_ : Fintype J') (ν' : J' → ℝ) (S' : J' → L),
      (∀ j, 0 ≤ ν' j) ∧ (∑ j, ν' j = 1) ∧
      (∀ (z : Word 6), (∑ i, z i) = 0 → ∀ f : Word 6 → ℝ,
        (∑ j, ν' j * f (x (S' j) + z)) = ∑ j, ν' j * f (x (S' j))) ∧
      ∀ v, ∑ j, ν' j * zeroPay (d v (S' j)) = 0 := by
  -- The combined weights and rows on `I ⊕ J`.
  obtain ⟨ρ, hρl, hρr⟩ : ∃ ρ : I ⊕ J → ℝ,
      (∀ i, ρ (Sum.inl i) = 1 / 4 * μ i) ∧ ∀ j, ρ (Sum.inr j) = 3 / 4 * ν j :=
    ⟨Sum.elim (fun i => 1 / 4 * μ i) (fun j => 3 / 4 * ν j), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨T, hTl, hTr⟩ : ∃ T : I ⊕ J → L,
      (∀ i, T (Sum.inl i) = R i) ∧ ∀ j, T (Sum.inr j) = S j :=
    ⟨Sum.elim R S, fun _ => rfl, fun _ => rfl⟩
  -- A sum with the combined weights is the weighted sum of the two parts.
  have split : ∀ g : I ⊕ J → ℝ, ∑ p, ρ p * g p =
      1 / 4 * ∑ i, μ i * g (Sum.inl i) + 3 / 4 * ∑ j, ν j * g (Sum.inr j) := by
    intro g
    rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    simp only [hρl, hρr, mul_assoc]
  have hρ : ∀ p, 0 ≤ ρ p := by
    rintro (i | j)
    · rw [hρl]
      exact mul_nonneg (by norm_num) (hμ i)
    · rw [hρr]
      exact mul_nonneg (by norm_num) (hν j)
  have htot : ∑ p, ρ p = 1 := by
    have h := split fun _ => 1
    simp only [mul_one, htotal, htotal'] at h
    exact h.trans (by norm_num)
  have hpr : ∀ v, ∑ p, ρ p * zeroPay (d v (T p)) = 0 := by
    intro v
    have h := split fun p => zeroPay (d v (T p))
    simp only [hTl, hTr, hprice v, hprice' v] at h
    exact h.trans (by norm_num)
  -- Invariance for the pivot positions: the three-spoke calculation with `g w = f (place t w)`.
  have hsmall : ∀ w : Word 3, (∑ j, w j) = 0 → ∀ f : Word 6 → ℝ,
      (∑ p, ρ p * f (x (T p) + place t w)) = ∑ p, ρ p * f (x (T p)) := by
    intro w hw f
    have hl := split fun p => f (x (T p) + place t w)
    have hr := split fun p => f (x (T p))
    simp only [hTl, hTr, hzero, hplace, zero_add, ← Finset.sum_mul, htotal, one_mul] at hl hr
    have h3 : f (place t w) + 3 * ∑ j, ν j * f (place t (s j + w)) =
        f (place t 0) + 3 * ∑ j, ν j * f (place t (s j)) :=
      three_spoke_shift ν s htotal' hs hpay (fun u => f (place t u)) w hw
    simp only [place_add, place_zero] at h3
    refine hl.trans (Eq.trans ?_ hr.symm)
    linear_combination (1 / 4) * h3
  exact exists_uniform_mixture x d t ρ T hρ htot hpr hsmall hspan

#print axioms exists_combined_mixture

end RailBridge.Trail
