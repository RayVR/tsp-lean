import FiberDelete

/-!
# Internal edge set on fibers

Each fiber contains `k` heavy edges.
Remove one heavy edge of maximum cost from each fiber.
Add the matching edges of `M` to the other heavy edges.
This edge set connects each fiber and obeys the cost bound.
-/

namespace FundamentalMatch

open Finset FractionalCuts

noncomputable section

/-- Each fiber has at most one element in the complement of `A`.
The cost sum on `A` is not more than `(1 - 1 / k) * ∑ i, c i`. -/
theorem fiber_delete_price {I F : Type} [Fintype I] [DecidableEq F]
    (p : I → F) (k : ℕ) (hk : 0 < k)
    (hsize : ∀ j, (univ.filter fun i => p i = j).card = k)
    (c : I → ℝ) :
    ∃ A : Finset I, (∀ i j, i ∉ A → j ∉ A → p i = p j → i = j) ∧
      (∑ i ∈ A, c i) ≤ (1 - 1 / (k : ℝ)) * ∑ i, c i := by
  classical
  have hmax : ∀ j : F, ∃ m ∈ univ.filter (fun i => p i = j),
      ∀ i ∈ univ.filter (fun i => p i = j), c i ≤ c m := fun j =>
    exists_max_image _ c (card_pos.mp (by rw [hsize j]; exact hk))
  choose m hm hle using hmax
  let A : Finset I := univ.filter fun i => i ≠ m (p i)
  refine ⟨A, ?_, ?_⟩
  · intro i j hi hj hp
    have hi' : i = m (p i) := by simpa [A] using hi
    have hj' : j = m (p j) := by simpa [A] using hj
    rw [hi', hj', hp]
  · have hfib (j : F) :
        (∑ i ∈ A.filter (fun i => p i = j), c i) ≤
          (1 - 1 / (k : ℝ)) * ∑ i ∈ univ.filter (fun i => p i = j), c i := by
      let S : Finset I := univ.filter fun i => p i = j
      have hAeq : A.filter (fun i => p i = j) = S.erase (m j) := by
        ext i
        simp only [A, S, mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨hne, rfl⟩
          exact ⟨hne, rfl⟩
        · rintro ⟨hne, rfl⟩
          exact ⟨hne, rfl⟩
      have hsum_le : (∑ i ∈ S, c i) ≤ (k : ℝ) * c (m j) := by
        calc
          ∑ i ∈ S, c i ≤ ∑ _i ∈ S, c (m j) := sum_le_sum fun i hi => hle j i hi
          _ = (S.card : ℝ) * c (m j) := by simp
          _ = (k : ℝ) * c (m j) := by rw [hsize j]
      have herase : (∑ i ∈ S.erase (m j), c i) + c (m j) = ∑ i ∈ S, c i :=
        sum_erase_add S c (hm j)
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hcm : (1 / (k : ℝ)) * (∑ i ∈ S, c i) ≤ c (m j) := by
        rw [one_div, inv_mul_le_iff₀ hkpos]
        exact hsum_le
      rw [hAeq]
      linarith
    have hsumA :
        ∑ i ∈ A, c i = ∑ j ∈ univ.image p, ∑ i ∈ A.filter (fun i => p i = j), c i :=
      (sum_fiberwise_of_maps_to (g := p) (fun i _ => mem_image_of_mem p (mem_univ i)) c).symm
    have hsumU :
        ∑ i : I, c i = ∑ j ∈ univ.image p, ∑ i ∈ univ.filter (fun i => p i = j), c i :=
      (sum_fiberwise_of_maps_to (g := p) (fun i _ => mem_image_of_mem p (mem_univ i)) c).symm
    rw [hsumA, hsumU, mul_sum]
    exact sum_le_sum fun j _ => hfib j

/-- If each cut with two values separates a minimum of `k` pairs and the total count
is `k * Fintype.card F`, each fiber has size `k`. -/
theorem fiber_end_count {I F : Type} [Fintype I] [Fintype F] [DecidableEq F]
    (p : I × Bool → F) (k : ℕ)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (p (i,false)) ≠ g (p (i,true))).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F) :
    ∀ j, (univ.filter fun i => p i = j).card = k := by
  by_cases hnt : Nontrivial F
  · have hge : ∀ j : F, k ≤ (univ.filter fun i : I × Bool => p i = j).card := by
      intro j
      obtain ⟨j', hj'⟩ := exists_ne j
      let g : F → Bool := fun x => decide (x = j)
      have hg : ∃ a b, g a ≠ g b := ⟨j, j', by simp [g, hj']⟩
      have hkj := hcut g hg
      refine hkj.trans ?_
      rw [card_filter, card_filter, Fintype.sum_prod_type]
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.sum_bool]
      by_cases h0 : p (i, false) = j <;> by_cases h1 : p (i, true) = j <;>
        simp [g, h0, h1]
    have hsum :
        (∑ j : F, (univ.filter fun i : I × Bool => p i = j).card) = ∑ _j : F, k := by
      have hfib :=
        Finset.card_eq_sum_card_fiberwise (f := p) (s := (univ : Finset (I × Bool)))
          (t := (univ : Finset F)) (fun _ _ => mem_univ _)
      rw [← hfib, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm, hsize,
        sum_const, card_univ, smul_eq_mul, mul_comm]
    have heq := (sum_eq_sum_iff_of_le (fun j _ => hge j)).mp hsum.symm
    intro j
    exact (heq j (mem_univ j)).symm
  · intro j
    haveI : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
    haveI : Unique F := uniqueOfSubsingleton j
    have hall : (univ.filter fun i : I × Bool => p i = j) = univ := by
      ext i
      simp [Subsingleton.elim (p i) j]
    rw [hall, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm, hsize,
      Fintype.card_unique, mul_one]

#print axioms fiber_delete_price
#print axioms fiber_end_count

end

/-- There is an internal edge set that connects each fiber and obeys the cost bound. -/
theorem square_forest {I W F : Type} [Fintype I] [Fintype W] [Fintype F] [DecidableEq F]
    {v : (I × Bool × Bool) ≃ W} {M H : W → W} {pi : W → F}
    (hM : IsMatching M) (hMi : Internal pi M) (hHi : Internal pi H)
    (hc : FiberConnected pi M H) (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (k : ℕ) (hk : 0 < k)
    (hcut : ∀ g : F → Bool, (∃ i j, g i ≠ g j) →
      k ≤ (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card)
    (hsize : 2 * Fintype.card I = k * Fintype.card F)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) :
    ∃ (E : Type) (_ : Fintype E) (d : E → W × W),
      (∀ e, pi (d e).1 = pi (d e).2) ∧
      (∀ b : W → Bool, (∀ e, b (d e).1 = b (d e).2) → FiberConstant pi b) ∧
      (∑ e, c (d e).1 (d e).2) ≤ (∑ p, c p (M p)) / 2 +
        (1 - 1/(k : ℝ)) * ∑ i, ∑ b, c (v (i,b,false)) (v (i,b,true)) := by
  let p : I × Bool → F := fun x => pi (v (x.1, x.2, false))
  have hcnt : ∀ j, (univ.filter fun x => p x = j).card = k :=
    fiber_end_count p k hcut hsize
  obtain ⟨A, hA, hcostA⟩ :=
    fiber_delete_price p k hk hcnt fun x => c (v (x.1, x.2, false)) (v (x.1, x.2, true))
  obtain ⟨EM, hEM, dM, hMpi, hMinv, hMsum⟩ := fiber_match_edges hM hMi
  refine ⟨EM ⊕ A, inferInstance,
    Sum.elim dM fun x => (v (x.1.1, x.1.2, false), v (x.1.1, x.1.2, true)), ?_, ?_, ?_⟩
  · rintro (e | x)
    · exact hMpi e
    · simpa [hv x.1.1 x.1.2 false] using (hHi (v (x.1.1, x.1.2, false))).symm
  · intro b hb
    exact fiber_delete hM hMi hHi hc hv A hA b
      (hMinv b fun e => hb (Sum.inl e))
      (fun x hx => hb (Sum.inr ⟨x, hx⟩))
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hMsum c cs, sum_coe_sort A fun x => c (v (x.1, x.2, false)) (v (x.1, x.2, true))]
    rw [Fintype.sum_prod_type] at hcostA
    linarith

#print axioms square_forest

end FundamentalMatch
