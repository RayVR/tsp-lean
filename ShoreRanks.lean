import JointRank

namespace RailBridge.Uniform
open Finset TSPRealTours

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-!
# Rank estimate from shore exits

A closed label set with separated integer values has a cell that is not in `A`.
That cell contributes one or more units. The cut of the full set has even size.
Thus the total is even and positive. The rank estimate needs only two units.
-/

omit [Fintype V] in
private lemma shore_payment (K : Finset V) (F : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (f : Fin 3 → V → V)
    (a : V → ℕ)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0) ∨
      5 ≤ (F ∩ border g U).card + 2 * ∑ v ∈ U, a v)
    (A : Finset (Finset V))
    (hside : ∀ U : Finset V, U ∈ A ↔ U.Nonempty ∧ U ⊂ K ∧
      (F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0)
    (hsat : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      (∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U) →
      (∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U) →
      Even (F ∩ border g U).card)
    (hexit :
    let t := fun v (i : Fin 3) => f i v
    let cell := fun z => K.filter fun v => t v = z
    ∀ W : Finset (Fin 3 → V), W.Nonempty → W ⊆ K.image t →
      (∀ x ∈ W, ∀ y ∈ K.image t, x 0 = y 0 ∨ x 1 = y 1 → y ∈ W) →
      (∀ p : (Fin 3 → V) → ℤ, ∃ u v : V → ℤ, ∀ z ∈ W, p z = u (z 0) + v (z 1)) →
      ∃ z ∈ W, cell z ∉ A) :
    let t := fun v (i : Fin 3) => f i v
    let cell := fun z => K.filter fun v => t v = z
    let w := fun z => (F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v - 4
    ∀ W : Finset (Fin 3 → V), W.Nonempty → W ⊂ K.image t →
      (∀ x ∈ W, ∀ y ∈ K.image t, x 0 = y 0 ∨ x 1 = y 1 → y ∈ W) →
      (∀ p : (Fin 3 → V) → ℤ, ∃ u v : V → ℤ, ∀ z ∈ W, p z = u (z 0) + v (z 1)) →
      2 ≤ ∑ z ∈ W, w z := by
  intro t cell w W hWne hWss hWcl hsep
  let U := K.filter fun v => t v ∈ W
  obtain ⟨hUne, hUss⟩ := preimage_nonempty_ssubset K t W hWne hWss
  have hU0 : ∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U := fun x hx y hy h0 =>
    mem_filter.mpr ⟨hy, hWcl (t x) (mem_filter.mp hx).2 (t y) (mem_image_of_mem t hy) (Or.inl h0)⟩
  have hU1 : ∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U := fun x hx y hy h1 =>
    mem_filter.mpr ⟨hy, hWcl (t x) (mem_filter.mp hx).2 (t y) (mem_image_of_mem t hy) (Or.inr h1)⟩
  obtain ⟨k, hk⟩ := hsat U hUne hUss hU0 hU1
  have hcell : ∀ z ∈ W, (cell z).Nonempty ∧ cell z ⊂ K := fun z hz =>
    cell_nonempty_ssubset K t W hWss hUss hz
  have hadd : ∀ z ∈ W, w z + 4 = (F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v := by
    intro z hz
    have h4 : 4 ≤ (F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v := by
      rcases hcut (cell z) (hcell z hz).1 (hcell z hz).2 with ⟨hcard, _⟩ | h5 <;> omega
    dsimp only [w]
    omega
  have hsum : (∑ z ∈ W, w z) + W.card * 4 =
      (∑ z ∈ W, (F ∩ border g (cell z)).card) + 2 * ∑ z ∈ W, ∑ v ∈ cell z, a v := by
    calc
      (∑ z ∈ W, w z) + W.card * 4
        = ∑ z ∈ W, (w z + 4) := by rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ = ∑ z ∈ W, ((F ∩ border g (cell z)).card + 2 * ∑ v ∈ cell z, a v) :=
          sum_congr rfl hadd
      _ = (∑ z ∈ W, (F ∩ border g (cell z)).card) + 2 * ∑ z ∈ W, ∑ v ∈ cell z, a v := by
          rw [sum_add_distrib, ← mul_sum]
  obtain ⟨d, himg⟩ := image_close K F hs t W
  obtain ⟨z0, hz0, hz0A⟩ := hexit W hWne hWss.subset hWcl hsep
  have hpos : 1 ≤ w z0 := by
    have hcz := hcell z0 hz0
    rcases hcut (cell z0) hcz.1 hcz.2 with ⟨hcard, hzero⟩ | h5
    · exact (hz0A ((hside (cell z0)).mpr ⟨hcz.1, hcz.2, hcard, hzero⟩)).elim
    · dsimp only [w]; omega
  have hge1 : 1 ≤ ∑ z ∈ W, w z := hpos.trans (single_le_sum (fun _ _ => Nat.zero_le _) hz0)
  change (∑ z ∈ W, (F ∩ border g (cell z)).card) = (F ∩ border g U).card + 2 * d at himg
  omega

omit [Fintype V] in
/-- The cell condition gives the rank estimate. -/
theorem shore_ranks (K : Finset V) (hne : K.Nonempty) (F : Finset E)
    (hs : ∀ e ∈ F, (g e).1 ∈ K ∧ (g e).2 ∈ K)
    (f : Fin 3 → V → V)
    (a : V → ℕ) (ha : ∑ v ∈ K, a v ≤ 3)
    (hcut : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      ((F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0) ∨
      5 ≤ (F ∩ border g U).card + 2 * ∑ v ∈ U, a v)
    (A : Finset (Finset V))
    (hside : ∀ U : Finset V, U ∈ A ↔ U.Nonempty ∧ U ⊂ K ∧
      (F ∩ border g U).card = 4 ∧ (∑ v ∈ U, a v) = 0)
    (hsat : ∀ U : Finset V, U.Nonempty → U ⊂ K →
      (∀ x ∈ U, ∀ y ∈ K, f 0 x = f 0 y → y ∈ U) →
      (∀ x ∈ U, ∀ y ∈ K, f 1 x = f 1 y → y ∈ U) →
      Even (F ∩ border g U).card)
    (hexit :
    let t := fun v (i : Fin 3) => f i v
    let cell := fun z => K.filter fun v => t v = z
    ∀ W : Finset (Fin 3 → V), W.Nonempty → W ⊆ K.image t →
      (∀ x ∈ W, ∀ y ∈ K.image t, x 0 = y 0 ∨ x 1 = y 1 → y ∈ W) →
      (∀ p : (Fin 3 → V) → ℤ, ∃ u v : V → ℤ, ∀ z ∈ W, p z = u (z 0) + v (z 1)) →
      ∃ z ∈ W, cell z ∉ A) :
    (∑ i, ((K.image (f i)).card - 1)) ≤
      (F.filter fun e => (fun i => f i (g e).1) ≠ fun i => f i (g e).2).card := by
  apply class_bound K hne F hs f a ha
  · exact fun U hn hu => (hcut U hn hu).imp_left And.left
  · exact shore_payment K F hs f a hcut A hside hsat hexit

#print axioms shore_ranks

end RailBridge.Uniform
