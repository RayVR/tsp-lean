import ChainLinks

/-!
Cut sums for `combined` on `Bool × V`.
The directed sum is equal to the sum of the two side terms and two times the terminal link count.
If `tips τ univ` has `3` elements and each side obeys the two lower limits, half of the directed sum is `2` or more.
This lower bound holds for each map `f : Bool × V → Bool` that is not constant.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem link_sum_eq (τ : V → V) (f : Bool × V → Bool) :
    ∑ u : Bool × V, ∑ v ∈ univ.filter (fun v => f u ≠ f v),
        (if link τ u = v then (1 : ℝ) else 0) =
      ((univ.filter (fun v => f (false, v) ≠ f (false, τ v))).card : ℝ) +
      ((univ.filter (fun v => f (true, v) ≠ f (true, τ v))).card : ℝ) +
      2 * (((tips τ univ).filter (fun v => f (false, v) ≠ f (true, v))).card : ℝ) := by
  have hinner : ∀ u : Bool × V,
      ∑ v ∈ univ.filter (fun v => f u ≠ f v), (if link τ u = v then (1 : ℝ) else 0) =
        if f u ≠ f (link τ u) then (1 : ℝ) else 0 := by
    intro u
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hsplit : ∀ (z : Bool) (v : V),
      (if f (z, v) ≠ f (link τ (z, v)) then (1 : ℝ) else 0) =
        (if f (z, v) ≠ f (z, τ v) then (1 : ℝ) else 0) +
        (if τ v = v ∧ f (z, v) ≠ f (!z, v) then (1 : ℝ) else 0) := by
    intro z v
    by_cases hτ : τ v = v
    · simp [link, hτ]
    · simp [link, hτ]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hcard : ∀ (p : V → Prop) [DecidablePred p],
      ∑ v : V, (if p v then (1 : ℝ) else 0) = ((univ.filter p).card : ℝ) := by
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard]
  have hfalse :
      univ.filter (fun v => τ v = v ∧ f (false, v) ≠ f (!false, v)) =
        (tips τ univ).filter (fun v => f (false, v) ≠ f (true, v)) := by
    ext v
    simp [tips]
  have htrue :
      univ.filter (fun v => τ v = v ∧ f (true, v) ≠ f (!true, v)) =
        (tips τ univ).filter (fun v => f (false, v) ≠ f (true, v)) := by
    ext v
    simp [tips, ne_comm]
  rw [hfalse, htrue]
  ring

omit [DecidableEq V] in
private theorem weight_sum_eq (X : Bool → V → V → ℝ) (f : Bool × V → Bool) :
    ∑ u : Bool × V, ∑ v ∈ univ.filter (fun v => f u ≠ f v),
        (if u.1 = v.1 then X u.1 u.2 v.2 else 0) =
      (∑ u, ∑ v ∈ univ.filter (fun v => f (false, u) ≠ f (false, v)), X false u v) +
      (∑ u, ∑ v ∈ univ.filter (fun v => f (true, u) ≠ f (true, v)), X true u v) := by
  simp_rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (z : Bool) (u : V),
      ∑ v : Bool × V, (if f (z, u) ≠ f v then (if z = v.1 then X z u v.2 else 0) else 0) =
        ∑ v : V, (if f (z, u) ≠ f (z, v) then X z u v else 0) := by
    intro z u
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases z <;> simp
  simp_rw [hinner]
  rw [Fintype.sum_bool, add_comm]

/-- The directed sum contains the two side terms and two times the number of terminal links across the cut. -/
theorem combined_cut_sum_eq (τ : V → V) (X : Bool → V → V → ℝ) (f : Bool × V → Bool) :
    ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), combined τ X u v =
      (((univ.filter (fun v => f (false, v) ≠ f (false, τ v))).card : ℝ) +
        ∑ u, ∑ v ∈ univ.filter (fun v => f (false, u) ≠ f (false, v)), X false u v) +
      (((univ.filter (fun v => f (true, v) ≠ f (true, τ v))).card : ℝ) +
        ∑ u, ∑ v ∈ univ.filter (fun v => f (true, u) ≠ f (true, v)), X true u v) +
      2 * (((tips τ univ).filter (fun v => f (false, v) ≠ f (true, v))).card : ℝ) := by
  have hdecomp :
      ∑ u : Bool × V, ∑ v ∈ univ.filter (fun v => f u ≠ f v), combined τ X u v =
        (∑ u : Bool × V, ∑ v ∈ univ.filter (fun v => f u ≠ f v),
          (if link τ u = v then (1 : ℝ) else 0)) +
        (∑ u : Bool × V, ∑ v ∈ univ.filter (fun v => f u ≠ f v),
          (if u.1 = v.1 then X u.1 u.2 v.2 else 0)) := by
    simp only [combined, Finset.sum_add_distrib]
  rw [hdecomp, link_sum_eq, weight_sum_eq]
  ring

omit [DecidableEq V] in
private theorem side_nonneg {τ : V → V} {X : Bool → V → V → ℝ}
    (hX : ∀ z u v, 0 ≤ X z u v) (z : Bool) (g : V → Bool) :
    0 ≤ ((univ.filter (fun v => g v ≠ g (τ v))).card : ℝ) +
      ∑ u, ∑ v ∈ univ.filter (fun v => g u ≠ g v), X z u v :=
  add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hX z u v)

/-- Terminal links and the two side bounds supply four directed crossings. -/
theorem four_of_side_bounds {τ : V → V} (htips : (tips τ univ).card = 3)
    (Y : Bool → (V → Bool) → ℝ) (hn : ∀ z g, 0 ≤ Y z g)
    (hY : ∀ z (g : V → Bool), (∃ x y, g x ≠ g y) →
      2 ≤ Y z g ∧ ((∃ c, ∀ u ∈ tips τ univ, g u = c) → 4 ≤ Y z g))
    (f : Bool × V → Bool) (hf : ∃ a b, f a ≠ f b) :
    4 ≤ Y false (fun u => f (false,u)) + Y true (fun u => f (true,u)) +
      2 * (((tips τ univ).filter (fun v => f (false,v) ≠ f (true,v))).card : ℝ) := by
  let f0 : V → Bool := fun u => f (false, u)
  let f1 : V → Bool := fun u => f (true, u)
  let Y0 := Y false f0
  let Y1 := Y true f1
  let K : Finset V := (tips τ univ).filter (fun v => f (false, v) ≠ f (true, v))
  change 4 ≤ Y0 + Y1 + 2 * (K.card : ℝ)
  have hY0_nn : 0 ≤ Y0 := hn false f0
  have hY1_nn : 0 ≤ Y1 := hn true f1
  have hK_nn : (0 : ℝ) ≤ (K.card : ℝ) := Nat.cast_nonneg _
  have htips_ne : (tips τ univ).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := htips_ne
  by_cases h0 : ∃ x y, f0 x ≠ f0 y
  · by_cases h1 : ∃ x y, f1 x ≠ f1 y
    · have hb0 : 2 ≤ Y0 := (hY false f0 h0).1
      have hb1 : 2 ≤ Y1 := (hY true f1 h1).1
      linarith
    · push_neg at h1
      by_cases hK : K.Nonempty
      · have hb0 : 2 ≤ Y0 := (hY false f0 h0).1
        have hK1 : (1 : ℝ) ≤ (K.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hK
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hK
        have hconst0 : ∃ c, ∀ u ∈ tips τ univ, f0 u = c := by
          refine ⟨f1 v0, fun u hu => ?_⟩
          have heq : f (false, u) = f (true, u) := by
            exact not_ne_iff.mp fun hne => by
              have hmem : u ∈ K := Finset.mem_filter.mpr ⟨hu, hne⟩
              rw [hK] at hmem
              exact Finset.not_mem_empty u hmem
          exact heq.trans (h1 u v0)
        have hb0 : 4 ≤ Y0 := (hY false f0 h0).2 hconst0
        linarith
  · push_neg at h0
    by_cases h1 : ∃ x y, f1 x ≠ f1 y
    · by_cases hK : K.Nonempty
      · have hb1 : 2 ≤ Y1 := (hY true f1 h1).1
        have hK1 : (1 : ℝ) ≤ (K.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hK
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hK
        have hconst1 : ∃ c, ∀ u ∈ tips τ univ, f1 u = c := by
          refine ⟨f0 v0, fun u hu => ?_⟩
          have heq : f (false, u) = f (true, u) := by
            exact not_ne_iff.mp fun hne => by
              have hmem : u ∈ K := Finset.mem_filter.mpr ⟨hu, hne⟩
              rw [hK] at hmem
              exact Finset.not_mem_empty u hmem
          exact heq.symm.trans (h0 u v0)
        have hb1 : 4 ≤ Y1 := (hY true f1 h1).2 hconst1
        linarith
    · push_neg at h1
      have hall : ∀ v : V, f (false, v) ≠ f (true, v) := by
        intro v heq
        obtain ⟨⟨za, ua⟩, ⟨zb, ub⟩, hab⟩ := hf
        apply hab
        have hfa : ∀ z u, f (z, u) = f (false, v) := by
          intro z u
          cases z
          · exact h0 u v
          · exact (h1 u v).trans heq.symm
        exact (hfa za ua).trans (hfa zb ub).symm
      have hK_eq : K = tips τ univ := by
        ext v
        simp [K, hall v]
      have hK3 : (K.card : ℝ) = 3 := by
        rw [hK_eq, htips]
        norm_num
      linarith

/-- If `tips τ univ` has `3` elements and each side obeys the two lower limits, half of the
directed sum of `combined τ X` is `2` or more. This lower bound holds for each map
`f : Bool × V → Bool` that is not constant. -/
theorem half_combined_cut_sum_ge_two
    {τ : V → V} (htips : (tips τ univ).card = 3)
    {X : Bool → V → V → ℝ} (hX : ∀ z u v, 0 ≤ X z u v)
    (hY : ∀ z (g : V → Bool), (∃ x y, g x ≠ g y) →
      2 ≤ ((univ.filter (fun v => g v ≠ g (τ v))).card : ℝ) +
            ∑ u, ∑ v ∈ univ.filter (fun v => g u ≠ g v), X z u v ∧
      ((∃ c, ∀ u ∈ tips τ univ, g u = c) →
        4 ≤ ((univ.filter (fun v => g v ≠ g (τ v))).card : ℝ) +
              ∑ u, ∑ v ∈ univ.filter (fun v => g u ≠ g v), X z u v)) :
    ∀ f : Bool × V → Bool, (∃ a b, f a ≠ f b) →
      2 ≤ (1 / 2 : ℝ) *
        ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), combined τ X u v := by
  intro f hf
  rw [combined_cut_sum_eq]
  let Y := fun z (g : V → Bool) => ((univ.filter (fun v => g v ≠ g (τ v))).card : ℝ) +
    ∑ u, ∑ v ∈ univ.filter (fun v => g u ≠ g v), X z u v
  have h4 := four_of_side_bounds htips Y (side_nonneg hX) hY f hf
  exact (show (2 : ℝ) = (1 / 2) * 4 by norm_num).le.trans
    (mul_le_mul_of_nonneg_left h4 (by norm_num))

#print axioms combined_cut_sum_eq
#print axioms half_combined_cut_sum_ge_two

end TerminalChains
