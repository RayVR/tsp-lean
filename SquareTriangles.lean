import SquareSeparation

/-!
# Extreme square points from triangular pair constraints

Three pair cuts remove the alternating freedom on each square.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]

private def nextEquiv : Equiv.Perm (Bool × Bool) where
  toFun := next
  invFun := fun p => (!p.2, p.1)
  left_inv := by
    intro p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  right_inv := by
    intro p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private def cap : Equiv.Perm (I × Bool × Bool) :=
  Equiv.prodCongr (Equiv.refl I) nextEquiv

omit [Fintype I] [DecidableEq I] in
private theorem cap_apply (p : I × Bool × Bool) :
    cap p = (p.1, next p.2) := rfl

omit [Fintype I] [DecidableEq I] in
private theorem cap_no_two (p : I × Bool × Bool) : cap (cap p) ≠ p := by
  rcases p with ⟨i, a, b⟩
  cases a <;> cases b <;> simp [cap, nextEquiv, next]

private def corner (d : Bool) : Bool × Bool :=
  if d then (false, false) else (false, true)

private theorem axis_sum (a : Bool) (c : Bool × Bool → Bool)
    (hc : Along c a) (d : Bool × Bool → ℝ)
    (hd : ∀ p, d (next p) = -d p) :
    (∑ p, if c p ≠ c (next p) then d p else 0) = 2 * d (corner a) := by
  obtain ⟨t, ht⟩ := hc
  have hfun : c = fun p => axis a p ^^ t := funext ht
  subst c
  have h2 (p : Bool × Bool) : d (next (next p)) = d p := by
    rw [hd, hd]
    ring
  have hcross₀ : d (true, false) = d (false, true) := by
    simpa [next] using h2 (false, true)
  have hcross₁ : d (true, true) = d (false, false) := by
    simpa [next] using h2 (false, false)
  cases a <;> cases t <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, axis, next, corner] <;>
    linarith

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem along_nonconstant (v : I × Bool × Bool → V)
    (f : V → Bool) (i : I) (a : Bool) (h : Along (view v f i) a) :
    PathSubtour.Nonconstant f := by
  obtain ⟨t, ht⟩ := h
  cases a <;> cases t
  · refine ⟨v (i, (false, false)), v (i, (true, false)), ?_⟩
    change view v f i (false, false) ≠ view v f i (true, false)
    rw [ht, ht]
    decide
  · refine ⟨v (i, (false, false)), v (i, (true, false)), ?_⟩
    change view v f i (false, false) ≠ view v f i (true, false)
    rw [ht, ht]
    decide
  · refine ⟨v (i, (false, false)), v (i, (false, true)), ?_⟩
    change view v f i (false, false) ≠ view v f i (false, true)
    rw [ht, ht]
    decide
  · refine ⟨v (i, (false, false)), v (i, (false, true)), ?_⟩
    change view v f i (false, false) ≠ view v f i (false, true)
    rw [ht, ht]
    decide

private theorem pair_sum
    (v : I × Bool × Bool → V) (x : V → V → ℝ)
    (h : Point v x)
    (delta : I × Bool × Bool → ℝ)
    (halt : ∀ p, delta (cap p) = -delta p)
    {i j : I} {a b : Bool} (hij : i ≠ j)
    (f : V → Bool) (hf : price x f = 2)
    (hi : Along (view v f i) a) (hj : Along (view v f j) b) :
    (∑ p ∈ univ.filter (fun p => f (v p) ≠ f (v (cap p))), delta p) =
      2 * delta (i, corner a) + 2 * delta (j, corner b) := by
  simp only [cap_apply]
  rw [sum_filter, Fintype.sum_prod_type]
  change (∑ k, ∑ p : Bool × Bool,
    if view v f k p ≠ view v f k (next p) then delta (k, p) else 0) = _
  have hlocal (k : I) :
      (∑ p : Bool × Bool,
        if view v f k p ≠ view v f k (next p) then delta (k, p) else 0) =
      if k = i then 2 * delta (i, corner a)
      else if k = j then 2 * delta (j, corner b) else 0 := by
    by_cases hki : k = i
    · subst k
      rw [if_pos rfl]
      exact axis_sum a _ hi (fun p => delta (i, p)) fun p => halt (i, p)
    rw [if_neg hki]
    by_cases hkj : k = j
    · subst k
      rw [if_pos rfl]
      exact axis_sum b _ hj (fun p => delta (j, p)) fun p => halt (j, p)
    rw [if_neg hkj]
    apply sum_eq_zero
    intro p _
    rw [if_neg]
    exact fun hne => hne (h.constant_of_pair hij hf hi hj hki hkj p (next p))
  simp_rw [hlocal]
  have hj : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hrest : (∑ k ∈ ((univ : Finset I).erase i).erase j,
      if k = i then 2 * delta (i, corner a)
      else if k = j then 2 * delta (j, corner b) else 0) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk' := mem_erase.mp hk
    have hki := (mem_erase.mp hk'.2).1
    simp [hk'.1, hki]
  rw [← sum_erase_add univ _ (mem_univ i),
    ← sum_erase_add (univ.erase i) _ hj, hrest]
  rw [if_neg hij.symm]
  simp only [if_true]
  ring

/-- Three pair cuts at each square make the point extreme. -/
theorem Point.extreme_of_triangles
    (hn : 3 ≤ Fintype.card V) {v : I × Bool × Bool → V}
    {x : V → V → ℝ} (h : Point v x)
    (htri : ∀ i, ∃ j k d e r,
      Pair v x i j d e ∧ Pair v x j k e r ∧ Pair v x k i r d) :
    x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} := by
  apply RailBridge.Subdivision.extreme_of_cap_equations hn h.feasible v h.injective cap
  · intro delta halt hcuts p
    have hcut := hcuts cap_no_two
    rcases p with ⟨i, p⟩
    obtain ⟨j, k, a, b, c, hij, hjk, hki⟩ := htri i
    have hs (P : Pair v x i j a b) :
        2 * delta (i, corner a) + 2 * delta (j, corner b) = 0 := by
      obtain ⟨hP, f, hf, hi, hj⟩ := P
      have hne : PathSubtour.Nonconstant f := along_nonconstant v f i a hi
      have hz := hcut f hne hf
      rw [pair_sum v x h delta halt hP f hf hi hj] at hz
      exact hz
    have h1 := hs hij
    have h2 : 2 * delta (j, corner b) + 2 * delta (k, corner c) = 0 := by
      obtain ⟨hP, f, hf, hj, hk⟩ := hjk
      have hne : PathSubtour.Nonconstant f := along_nonconstant v f j b hj
      have hz := hcut f hne hf
      rw [pair_sum v x h delta halt hP f hf hj hk] at hz
      exact hz
    have h3 : 2 * delta (k, corner c) + 2 * delta (i, corner a) = 0 := by
      obtain ⟨hP, f, hf, hk, hi⟩ := hki
      have hne : PathSubtour.Nonconstant f := along_nonconstant v f k c hk
      have hz := hcut f hne hf
      rw [pair_sum v x h delta halt hP f hf hk hi] at hz
      exact hz
    have hi0 : delta (i, corner a) = 0 := by linarith
    have h00 := halt (i, (false, false))
    have h01 := halt (i, (false, true))
    have h10 := halt (i, (true, false))
    have h11 := halt (i, (true, true))
    simp only [cap_apply, next, Bool.not_false, Bool.not_true] at h00 h01 h10 h11
    have hcycle (q : Bool × Bool) : delta (i, q) = 0 := by
      cases a <;> rcases q with ⟨u, w⟩ <;> cases u <;> cases w <;>
        simp [corner] at hi0 ⊢ <;> linarith
    exact hcycle p
  · intro a b ha hb
    obtain ⟨i, p, hp⟩ := h.support a b ha hb
    exact ⟨(i, p), by simpa [cap_apply] using hp⟩

#print axioms Point.extreme_of_triangles

end

end SquareAxes
