import CutDictionary
import OrbitSparsity

open CutDictionary
open scoped BigOperators Matrix

namespace CutSupport

section QuartetDual

variable {V k : Type*}

/-- Two cuts are compatible when they are disjoint or nested. -/
def CompatibleWith (S S₀ : Finset V) : Prop :=
  Disjoint S S₀ ∨ S ⊆ S₀ ∨ S₀ ⊆ S

/-- A laminar family has pairwise compatible cuts. -/
theorem compatibleWith_of_isLaminar {C : k → Finset V} (hlam : IsLaminar C) (j j₀ : k) :
    CompatibleWith (C j) (C j₀) :=
  hlam j j₀

/-- Dual vector on four oriented pairs with values `1 / 4` on `e₁, e₂` and `-1 / 4` on `f₁, f₂`. -/
def quartetDual [DecidableEq V] (e₁ e₂ f₁ f₂ : OrientedPair V) : OrientedPair V → ℚ :=
  fun e =>
    if e = e₁ ∨ e = e₂ then 1 / 4
    else if e = f₁ ∨ e = f₂ then -(1 / 4)
    else 0

private lemma hasEndpoints_ne_endpoints {e : OrientedPair V} {u v : V}
    (he : HasEndpoints e u v) : u ≠ v := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa [h1, h2] using e.2
  · simpa [h1, h2] using e.2.symm

private lemma distinct_of_separatesQuartet {S₀ : Finset V} {a b c d : V}
    {e₁ e₂ : OrientedPair V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hab : a ≠ b := hasEndpoints_ne_endpoints he₁
  have hcd : c ≠ d := hasEndpoints_ne_endpoints he₂
  rcases hsep with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · exact ⟨hab, fun h => hc (h ▸ ha), fun h => hd (h ▸ ha),
      fun h => hc (h ▸ hb), fun h => hd (h ▸ hb), hcd⟩
  · exact ⟨hab, fun h => ha (h ▸ hc), fun h => ha (h ▸ hd),
      fun h => hb (h ▸ hc), fun h => hb (h ▸ hd), hcd⟩

private lemma hasEndpoints_symm {e : OrientedPair V} {u v : V}
    (he : HasEndpoints e u v) : HasEndpoints e v u :=
  he.elim Or.inr Or.inl

private lemma hasEndpoints_pair_ne {e f : OrientedPair V} {u v x y : V}
    (he : HasEndpoints e u v) (hf : HasEndpoints f x y)
    (hux : u ≠ x ∨ v ≠ y) (huy : u ≠ y ∨ v ≠ x) : e ≠ f := by
  intro h
  subst h
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hux.elim (fun h' => h' (h1.symm.trans h3)) (fun h' => h' (h2.symm.trans h4))
  · exact huy.elim (fun h' => h' (h1.symm.trans h3)) (fun h' => h' (h2.symm.trans h4))
  · exact huy.elim (fun h' => h' (h2.symm.trans h4)) (fun h' => h' (h1.symm.trans h3))
  · exact hux.elim (fun h' => h' (h2.symm.trans h4)) (fun h' => h' (h1.symm.trans h3))

private lemma pairs_distinct_of_vertices {a b c d : V}
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hcd : c ≠ d)
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d) :
    e₁ ≠ e₂ ∧ e₁ ≠ f₁ ∧ e₁ ≠ f₂ ∧ e₂ ≠ f₁ ∧ e₂ ≠ f₂ ∧ f₁ ≠ f₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasEndpoints_pair_ne he₁ he₂ (Or.inl hac) (Or.inl had)
  · exact hasEndpoints_pair_ne he₁ hf₁ (Or.inr hbc) (Or.inl hac)
  · exact hasEndpoints_pair_ne he₁ hf₂ (Or.inl hab) (Or.inl had)
  · exact hasEndpoints_pair_ne he₂ hf₁ (Or.inl hac.symm) (Or.inr had.symm)
  · exact hasEndpoints_pair_ne he₂ hf₂ (Or.inl hbc.symm) (Or.inl hcd)
  · exact hasEndpoints_pair_ne hf₁ hf₂ (Or.inl hab) (Or.inl had)

private lemma sum_orientedPair_support4 [Fintype V] [DecidableEq V] {R : Type*} [AddCommMonoid R]
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ f₁) (h14 : e₁ ≠ f₂)
    (h23 : e₂ ≠ f₁) (h24 : e₂ ≠ f₂) (h34 : f₁ ≠ f₂)
    (g : OrientedPair V → R)
    (hg : ∀ e : OrientedPair V, e ≠ e₁ → e ≠ e₂ → e ≠ f₁ → e ≠ f₂ → g e = 0) :
    ∑ e : OrientedPair V, g e = g e₁ + g e₂ + g f₁ + g f₂ := by
  let s : Finset (OrientedPair V) := {e₁, e₂, f₁, f₂}
  have hsub : ∑ e : OrientedPair V, g e = ∑ e ∈ s, g e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ s) fun e _ hnot => ?_
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hg e hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
  rw [hsub]
  have hm1 : e₁ ∉ ({e₂, f₁, f₂} : Finset (OrientedPair V)) := by simp [h12, h13, h14]
  have hm2 : e₂ ∉ ({f₁, f₂} : Finset (OrientedPair V)) := by simp [h23, h24]
  have hm3 : f₁ ∉ ({f₂} : Finset (OrientedPair V)) := by simp [h34]
  simp only [s, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
    Finset.sum_singleton, add_assoc]

private lemma quartetDual_eval [DecidableEq V] {e₁ e₂ f₁ f₂ : OrientedPair V}
    (h13 : e₁ ≠ f₁) (h14 : e₁ ≠ f₂) (h23 : e₂ ≠ f₁) (h24 : e₂ ≠ f₂) :
    quartetDual e₁ e₂ f₁ f₂ e₁ = 1 / 4 ∧
    quartetDual e₁ e₂ f₁ f₂ e₂ = 1 / 4 ∧
    quartetDual e₁ e₂ f₁ f₂ f₁ = -(1 / 4) ∧
    quartetDual e₁ e₂ f₁ f₂ f₂ = -(1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [quartetDual]
  · simp [quartetDual]
  · simp [quartetDual, h13.symm, h23.symm]
  · simp [quartetDual, h14.symm, h24.symm]

private lemma quartetDual_eq_zero_of_ne [DecidableEq V] {e₁ e₂ f₁ f₂ e : OrientedPair V}
    (h1 : e ≠ e₁) (h2 : e ≠ e₂) (h3 : e ≠ f₁) (h4 : e ≠ f₂) :
    quartetDual e₁ e₂ f₁ f₂ e = 0 := by
  simp [quartetDual, h1, h2, h3, h4]

private lemma incidence_apply_of_hasEndpoints [DecidableEq V]
    {e : OrientedPair V} {u w : V} (he : HasEndpoints e u w) (v : V) :
    incidenceMatrix V v e = (if v = u then (1 : ℚ) else 0) + (if v = w then 1 else 0) := by
  have huw : u ≠ w := hasEndpoints_ne_endpoints he
  have hcond : (v = e.1.1 ∨ v = e.1.2) ↔ (v = u ∨ v = w) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2, or_comm]
  simp only [incidenceMatrix, Matrix.of_apply, hcond]
  by_cases hvu : v = u
  · simp [hvu, huw]
  · by_cases hvw : v = w <;> simp [hvu, hvw, huw.symm]

private lemma cutSemimetric_of_hasEndpoints [DecidableEq V]
    (S : Finset V) {e : OrientedPair V} {u w : V} (he : HasEndpoints e u w) :
    cutSemimetric S e.1.1 e.1.2 = cutSemimetric S u w := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, cutSemimetric_symm]

/-- For four different oriented pairs, the support of `quartetDual` is those four pairs. -/
theorem quartetDual_support [DecidableEq V] {e₁ e₂ f₁ f₂ : OrientedPair V}
    (h13 : e₁ ≠ f₁) (h14 : e₁ ≠ f₂) (h23 : e₂ ≠ f₁) (h24 : e₂ ≠ f₂) :
    Function.support (quartetDual e₁ e₂ f₁ f₂) = {e₁, e₂, f₁, f₂} := by
  obtain ⟨hv1, hv2, hv3, hv4⟩ := quartetDual_eval h13 h14 h23 h24
  ext e
  simp only [Function.mem_support, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hne
    by_contra hnot
    push_neg at hnot
    exact hne (quartetDual_eq_zero_of_ne hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
  · rintro (rfl | rfl | rfl | rfl)
    · rw [hv1]; norm_num
    · rw [hv2]; norm_num
    · rw [hv3]; norm_num
    · rw [hv4]; norm_num

/-- The support of `quartetDual` on four different oriented pairs has four elements. -/
theorem quartetDual_ncard_support [DecidableEq V] {e₁ e₂ f₁ f₂ : OrientedPair V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ f₁) (h14 : e₁ ≠ f₂)
    (h23 : e₂ ≠ f₁) (h24 : e₂ ≠ f₂) (h34 : f₁ ≠ f₂) :
    Set.ncard (Function.support (quartetDual e₁ e₂ f₁ f₂)) = 4 := by
  rw [quartetDual_support h13 h14 h23 h24]
  have h1 : e₁ ∉ ({e₂, f₁, f₂} : Set (OrientedPair V)) := by simp [h12, h13, h14]
  have h2 : e₂ ∉ ({f₁, f₂} : Set (OrientedPair V)) := by simp [h23, h24]
  have h3 : f₁ ∉ ({f₂} : Set (OrientedPair V)) := by simp [h34]
  rw [Set.ncard_insert_of_not_mem h1 (Set.toFinite _),
    Set.ncard_insert_of_not_mem h2 (Set.toFinite _),
    Set.ncard_insert_of_not_mem h3 (Set.toFinite _),
    Set.ncard_singleton]

/-- The `ℓ₁` norm of `quartetDual` on four different oriented pairs is `1`. -/
theorem quartetDual_l1_norm [Fintype V] [DecidableEq V] {e₁ e₂ f₁ f₂ : OrientedPair V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ f₁) (h14 : e₁ ≠ f₂)
    (h23 : e₂ ≠ f₁) (h24 : e₂ ≠ f₂) (h34 : f₁ ≠ f₂) :
    ∑ e : OrientedPair V, |quartetDual e₁ e₂ f₁ f₂ e| = 1 := by
  obtain ⟨hv1, hv2, hv3, hv4⟩ := quartetDual_eval h13 h14 h23 h24
  rw [sum_orientedPair_support4 h12 h13 h14 h23 h24 h34 _ fun e h1 h2 h3 h4 => by
    rw [quartetDual_eq_zero_of_ne h1 h2 h3 h4, abs_zero]]
  rw [hv1, hv2, hv3, hv4]
  simp only [abs_eq_max_neg]
  norm_num

/-- Dot product of a rational cost vector with `quartetDual`. -/
theorem quartetDual_dotProduct [Fintype V] [DecidableEq V]
    (q : OrientedPair V → ℚ) {e₁ e₂ f₁ f₂ : OrientedPair V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ f₁) (h14 : e₁ ≠ f₂)
    (h23 : e₂ ≠ f₁) (h24 : e₂ ≠ f₂) (h34 : f₁ ≠ f₂) :
    q ⬝ᵥ quartetDual e₁ e₂ f₁ f₂ = (q e₁ + q e₂ - q f₁ - q f₂) / 4 := by
  obtain ⟨hv1, hv2, hv3, hv4⟩ := quartetDual_eval h13 h14 h23 h24
  simp only [dotProduct]
  rw [sum_orientedPair_support4 h12 h13 h14 h23 h24 h34 _ fun e h1 h2 h3 h4 => by
    rw [quartetDual_eq_zero_of_ne h1 h2 h3 h4, mul_zero]]
  rw [hv1, hv2, hv3, hv4]
  ring

/-- Dot product of a real cost vector with the real cast of `quartetDual`. -/
theorem quartetDual_dotProduct_real [Fintype V] [DecidableEq V]
    (q : OrientedPair V → ℝ) {e₁ e₂ f₁ f₂ : OrientedPair V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ f₁) (h14 : e₁ ≠ f₂)
    (h23 : e₂ ≠ f₁) (h24 : e₂ ≠ f₂) (h34 : f₁ ≠ f₂) :
    q ⬝ᵥ RationalOrbit.castVec (quartetDual e₁ e₂ f₁ f₂) =
      (q e₁ + q e₂ - q f₁ - q f₂) / 4 := by
  obtain ⟨hv1, hv2, hv3, hv4⟩ := quartetDual_eval h13 h14 h23 h24
  simp only [dotProduct, RationalOrbit.castVec]
  rw [sum_orientedPair_support4 h12 h13 h14 h23 h24 h34 _ fun e h1 h2 h3 h4 => by
    rw [quartetDual_eq_zero_of_ne h1 h2 h3 h4, Rat.cast_zero, mul_zero]]
  rw [hv1, hv2, hv3, hv4]
  push_cast
  ring

/-- The quartet dual vector annihilates the incidence matrix of `V`. -/
theorem quartetDual_incidence_mulVec [Fintype V] [DecidableEq V]
    {a b c d : V} {e₁ e₂ f₁ f₂ : OrientedPair V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hcd : c ≠ d)
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d) :
    incidenceMatrix V *ᵥ quartetDual e₁ e₂ f₁ f₂ = 0 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pairs_distinct_of_vertices hab hac had hbc hcd he₁ he₂ hf₁ hf₂
  obtain ⟨hv1, hv2, hv3, hv4⟩ := quartetDual_eval h13 h14 h23 h24
  funext v
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [sum_orientedPair_support4 h12 h13 h14 h23 h24 h34 _ fun e h1 h2 h3 h4 => by
    rw [quartetDual_eq_zero_of_ne h1 h2 h3 h4, mul_zero]]
  rw [hv1, hv2, hv3, hv4,
    incidence_apply_of_hasEndpoints he₁ v, incidence_apply_of_hasEndpoints he₂ v,
    incidence_apply_of_hasEndpoints hf₁ v, incidence_apply_of_hasEndpoints hf₂ v]
  ring

/-- The reversal dual gives `-1 / 2` for a compatible cut that separates `a b | c d`. The other compatible cuts give zero. -/
theorem quartetDual_cutMatrix_apply [Fintype V] [DecidableEq V]
    (C : k → Finset V) {S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    {j : k} (hcomp : CompatibleWith (C j) S₀) :
    ((cutMatrix C)ᵀ *ᵥ quartetDual e₁ e₂ f₁ f₂) j =
      if SeparatesQuartet (C j) a b c d then -(1 / 2) else 0 := by
  obtain ⟨hab, hac, had, hbc, _, hcd⟩ := distinct_of_separatesQuartet hsep he₁ he₂
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pairs_distinct_of_vertices hab hac had hbc hcd he₁ he₂ hf₁ hf₂
  obtain ⟨hv1, hv2, hv3, hv4⟩ := quartetDual_eval h13 h14 h23 h24
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cutMatrix, Matrix.of_apply]
  rw [sum_orientedPair_support4 h12 h13 h14 h23 h24 h34 _ fun e h1 h2 h3 h4 => by
    rw [quartetDual_eq_zero_of_ne h1 h2 h3 h4, mul_zero]]
  rw [hv1, hv2, hv3, hv4,
    cutSemimetric_of_hasEndpoints (C j) he₁, cutSemimetric_of_hasEndpoints (C j) he₂,
    cutSemimetric_of_hasEndpoints (C j) hf₁, cutSemimetric_of_hasEndpoints (C j) hf₂]
  have hrew :
      cutSemimetric (C j) a b * (1 / 4) + cutSemimetric (C j) c d * (1 / 4) +
          cutSemimetric (C j) a c * -(1 / 4) + cutSemimetric (C j) b d * -(1 / 4) =
        -(cutSemimetric (C j) a c + cutSemimetric (C j) b d -
            cutSemimetric (C j) a b - cutSemimetric (C j) c d) / 4 := by
    ring
  rw [hrew, cutSemimetric_quartet_eq_of_noncrossing hsep hcomp]
  split_ifs <;> norm_num

/-- The reversal dual satisfies all dual conditions for a compatible cut family. -/
theorem quartetDual_feasible [Fintype V] [DecidableEq V]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    {S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (hcomp : ∀ j : k, CompatibleWith (C j) S₀)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d) :
    Set.ncard (Function.support (quartetDual e₁ e₂ f₁ f₂)) = 4 ∧
    incidenceMatrix V *ᵥ quartetDual e₁ e₂ f₁ f₂ = 0 ∧
    (∀ j : k, ((cutMatrix C)ᵀ *ᵥ quartetDual e₁ e₂ f₁ f₂) j ≤ 0) ∧
    ∑ e : OrientedPair V, |quartetDual e₁ e₂ f₁ f₂ e| = 1 ∧
    q ⬝ᵥ quartetDual e₁ e₂ f₁ f₂ = (q e₁ + q e₂ - q f₁ - q f₂) / 4 := by
  obtain ⟨hab, hac, had, hbc, _, hcd⟩ := distinct_of_separatesQuartet hsep he₁ he₂
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pairs_distinct_of_vertices hab hac had hbc hcd he₁ he₂ hf₁ hf₂
  refine ⟨quartetDual_ncard_support h12 h13 h14 h23 h24 h34,
    quartetDual_incidence_mulVec hab hac had hbc hcd he₁ he₂ hf₁ hf₂,
    ?_, quartetDual_l1_norm h12 h13 h14 h23 h24 h34,
    quartetDual_dotProduct q h12 h13 h14 h23 h24 h34⟩
  intro j
  rw [quartetDual_cutMatrix_apply C hsep he₁ he₂ hf₁ hf₂ (hcomp j)]
  split_ifs <;> norm_num

/-- On a cut column compatible with `S₀`, the cross-sum dual gives `0`. -/
theorem crossSumDual_cutMatrix_apply [Fintype V] [DecidableEq V]
    (C : k → Finset V) {S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (hab : a ≠ b) (hcd : c ≠ d)
    {f₁ f₂ g₁ g₂ : OrientedPair V}
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    (hg₁ : HasEndpoints g₁ a d) (hg₂ : HasEndpoints g₂ b c)
    {j : k} (hcomp : CompatibleWith (C j) S₀) :
    ((cutMatrix C)ᵀ *ᵥ quartetDual f₁ f₂ g₁ g₂) j = 0 := by
  have ⟨hac, had, hbd⟩ : a ≠ c ∧ a ≠ d ∧ b ≠ d := by
    rcases hsep with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · exact ⟨fun h => hc (h ▸ ha), fun h => hd (h ▸ ha), fun h => hd (h ▸ hb)⟩
    · exact ⟨fun h => ha (h ▸ hc), fun h => ha (h ▸ hd), fun h => hb (h ▸ hd)⟩
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pairs_distinct_of_vertices hac had hab hcd hbd.symm
      hf₁ (hasEndpoints_symm hf₂) hg₁ (hasEndpoints_symm hg₂)
  obtain ⟨hv1, hv2, hv3, hv4⟩ := quartetDual_eval h13 h14 h23 h24
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cutMatrix, Matrix.of_apply]
  rw [sum_orientedPair_support4 h12 h13 h14 h23 h24 h34 _ fun e h1 h2 h3 h4 => by
    rw [quartetDual_eq_zero_of_ne h1 h2 h3 h4, mul_zero]]
  rw [hv1, hv2, hv3, hv4,
    cutSemimetric_of_hasEndpoints (C j) hf₁, cutSemimetric_of_hasEndpoints (C j) hf₂,
    cutSemimetric_of_hasEndpoints (C j) hg₁, cutSemimetric_of_hasEndpoints (C j) hg₂]
  have h1 := cutSemimetric_quartet_eq_of_noncrossing (S := C j) hsep hcomp
  have h2 := cutSemimetric_quartet_eq_of_noncrossing (S := C j)
    (separatesQuartet_comm_right hsep) hcomp
  rw [cutSemimetric_symm (C j) d c] at h2
  by_cases h : SeparatesQuartet (C j) a b c d
  · rw [if_pos h] at h1
    rw [if_pos (separatesQuartet_comm_right h)] at h2
    linarith
  · rw [if_neg h] at h1
    rw [if_neg (fun h' => h (separatesQuartet_comm_right h'))] at h2
    linarith

end QuartetDual

section ObstructionCertificates

variable {V k : Type*}

private lemma sub_realGaugeCutSum_eq_reweight [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℝ) (p : V → ℝ) (w : k → ℝ) :
    (fun e : OrientedPair V => q e - realGaugeCutSum C p w e) =
      EqualityOrbit.reweight (RationalOrbit.castMatrix (incidenceMatrix V)) q (-p) -
        RationalOrbit.castMatrix (cutMatrix C) *ᵥ w := by
  have h := realGaugeCutSum_eq_mulVec C p w
  funext e
  have he := congrFun h e
  simp only [EqualityOrbit.reweight, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_neg, Pi.neg_apply,
    he]
  ring

private lemma castVec_mulVec_rat {α β : Type*} [Fintype β]
    (M : Matrix α β ℚ) (v : β → ℚ) :
    RationalOrbit.castVec (M *ᵥ v) =
      RationalOrbit.castMatrix M *ᵥ RationalOrbit.castVec v := by
  funext a
  simp [RationalOrbit.castVec, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct]

private lemma cast_l1_norm {α : Type*} [Fintype α] (v : α → ℚ) :
    ∑ i : α, |RationalOrbit.castVec v i| = ((∑ i : α, |v i| : ℚ) : ℝ) := by
  simp [RationalOrbit.castVec]

private lemma dual_weak_lower_bound [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℝ) (p : V → ℝ) (w : k → ℝ)
    (z : OrientedPair V → ℚ)
    (hw : ∀ j : k, 0 ≤ w j)
    (hker : incidenceMatrix V *ᵥ z = 0)
    (hcone : ∀ j : k, ((cutMatrix C)ᵀ *ᵥ z) j ≤ 0)
    (hl1 : ∑ e : OrientedPair V, |z e| ≤ 1) :
    q ⬝ᵥ RationalOrbit.castVec z ≤ ‖fun e : OrientedPair V => q e - realGaugeCutSum C p w e‖ := by
  rw [sub_realGaugeCutSum_eq_reweight]
  have hkerR :
      RationalOrbit.castMatrix (incidenceMatrix V) *ᵥ RationalOrbit.castVec z = 0 := by
    rw [← castVec_mulVec_rat, hker]
    funext v
    simp [RationalOrbit.castVec]
  have hconeR :
      ∀ j : k, ((RationalOrbit.castMatrix (cutMatrix C))ᵀ *ᵥ RationalOrbit.castVec z) j ≤ 0 := by
    intro j
    have hcast :
        ((RationalOrbit.castMatrix (cutMatrix C))ᵀ *ᵥ RationalOrbit.castVec z) j =
          ((((cutMatrix C)ᵀ *ᵥ z) j : ℚ) : ℝ) := by
      simpa [RationalOrbit.castVec] using (congrFun (castVec_mulVec_rat (cutMatrix C)ᵀ z) j).symm
    rw [hcast]
    exact_mod_cast hcone j
  have hl1R : ∑ e : OrientedPair V, |RationalOrbit.castVec z e| ≤ 1 := by
    rw [cast_l1_norm]
    exact_mod_cast hl1
  exact OrbitCone.weak_duality (RationalOrbit.castMatrix (incidenceMatrix V)) q
    (RationalOrbit.castMatrix (cutMatrix C)) (-p) w (RationalOrbit.castVec z)
    hw hkerR hconeR hl1R

/-- The minimum radius for compatible cuts and vertex potentials is bounded below by one quarter of the positive reversal gap. -/
theorem quartet_reversal_lower_bound [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℝ)
    {S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (hcomp : ∀ j : k, CompatibleWith (C j) S₀)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    (p : V → ℝ) (w : k → ℝ) (hw : ∀ j : k, 0 ≤ w j) :
    max 0 ((q e₁ + q e₂ - q f₁ - q f₂) / 4) ≤
      ‖fun e : OrientedPair V => q e - realGaugeCutSum C p w e‖ := by
  obtain ⟨hab, hac, had, hbc, _, hcd⟩ := distinct_of_separatesQuartet hsep he₁ he₂
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pairs_distinct_of_vertices hab hac had hbc hcd he₁ he₂ hf₁ hf₂
  obtain ⟨_, hker, hcone, hl1, _⟩ :=
    quartetDual_feasible C (fun _ => 0) hsep hcomp he₁ he₂ hf₁ hf₂
  refine max_le (norm_nonneg _) ?_
  rw [← quartetDual_dotProduct_real q h12 h13 h14 h23 h24 h34]
  exact dual_weak_lower_bound C q p w (quartetDual e₁ e₂ f₁ f₂) hw hker hcone hl1.le

/-- A positive reversal gap implies a minimum radius of one quarter of that gap or more. -/
theorem compatible_split_incompatibility [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℝ)
    {S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (hcomp : ∀ j : k, CompatibleWith (C j) S₀)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    {r : ℝ} (hr : 4 * r < q e₁ + q e₂ - q f₁ - q f₂) :
    ¬ ∃ (p : V → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧
      ‖fun e : OrientedPair V => q e - realGaugeCutSum C p w e‖ ≤ r := by
  rintro ⟨p, w, hw, hnorm⟩
  have hlb :=
    (le_max_right 0 ((q e₁ + q e₂ - q f₁ - q f₂) / 4)).trans
      (quartet_reversal_lower_bound C q hsep hcomp he₁ he₂ hf₁ hf₂ p w hw)
  linarith

/-- A minimum weight `w₀` on a cut `C j₀` that separates `a b | c d` adds `2 * w₀` to the reversal bound. -/
theorem quartet_mandatory_weight_lower_bound [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℝ)
    {S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (hcomp : ∀ j : k, CompatibleWith (C j) S₀)
    {j₀ : k} (hsep₀ : SeparatesQuartet (C j₀) a b c d)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    (p : V → ℝ) (w : k → ℝ) (hw : ∀ j : k, 0 ≤ w j)
    {w₀ : ℝ} (hw₀ : w₀ ≤ w j₀) :
    (q e₁ + q e₂ - q f₁ - q f₂ + 2 * w₀) / 4 ≤
      ‖fun e : OrientedPair V => q e - realGaugeCutSum C p w e‖ := by
  classical
  let w' : k → ℝ := fun j => if j = j₀ then w j - w₀ else w j
  let q' : OrientedPair V → ℝ := fun e => q e - w₀ * (cutSemimetric (C j₀) e.1.1 e.1.2 : ℝ)
  have hw' : ∀ j : k, 0 ≤ w' j := by
    intro j
    by_cases hj : j = j₀
    · simp only [w', if_pos hj]
      rw [hj]
      linarith
    · simp only [w', if_neg hj]
      exact hw j
  have hres_eq :
      (fun e : OrientedPair V => q e - realGaugeCutSum C p w e) =
        (fun e : OrientedPair V => q' e - realGaugeCutSum C p w' e) := by
    funext e
    have hsum :
        (∑ j : k, w' j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ)) =
          (∑ j : k, w j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ)) -
            w₀ * (cutSemimetric (C j₀) e.1.1 e.1.2 : ℝ) := by
      have hterm :
          ∀ j : k,
            w' j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ) =
              w j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ) -
                if j = j₀ then w₀ * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ) else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [w', hj, sub_mul]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [q', realGaugeCutSum, hsum]
    ring
  have hgap_eq :
      q' e₁ + q' e₂ - q' f₁ - q' f₂ = q e₁ + q e₂ - q f₁ - q f₂ + 2 * w₀ := by
    have hcut_val := cutSemimetric_quartet_eq_of_noncrossing (S := C j₀) hsep₀
      (Or.inr (Or.inl subset_rfl))
    rw [if_pos hsep₀] at hcut_val
    have hcutR :
        (cutSemimetric (C j₀) a c : ℝ) + (cutSemimetric (C j₀) b d : ℝ) -
          (cutSemimetric (C j₀) a b : ℝ) - (cutSemimetric (C j₀) c d : ℝ) = 2 := by
      exact_mod_cast hcut_val
    simp only [q', cutSemimetric_of_hasEndpoints (C j₀) he₁,
      cutSemimetric_of_hasEndpoints (C j₀) he₂,
      cutSemimetric_of_hasEndpoints (C j₀) hf₁,
      cutSemimetric_of_hasEndpoints (C j₀) hf₂]
    linear_combination w₀ * hcutR
  have hlb :=
    (le_max_right 0 ((q' e₁ + q' e₂ - q' f₁ - q' f₂) / 4)).trans
      (quartet_reversal_lower_bound C q' hsep hcomp he₁ he₂ hf₁ hf₂ p w' hw')
  rw [hgap_eq, ← hres_eq] at hlb
  exact hlb

/-- A mandatory split weight gives the lower bound `(reversal + 2 * w₀) / 4` on the radius. -/
theorem laminar_split_incompatibility [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℝ)
    (hlam : IsLaminar C)
    {a b c d : V} {j₀ : k} (hsep : SeparatesQuartet (C j₀) a b c d)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    {w₀ r : ℝ} (hr : 4 * r < q e₁ + q e₂ - q f₁ - q f₂ + 2 * w₀) :
    ¬ ∃ (p : V → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧ w₀ ≤ w j₀ ∧
      ‖fun e : OrientedPair V => q e - realGaugeCutSum C p w e‖ ≤ r := by
  rintro ⟨p, w, hw, hw₀, hnorm⟩
  have hlb :=
    quartet_mandatory_weight_lower_bound C q hsep (fun j => compatibleWith_of_isLaminar hlam j j₀)
      hsep he₁ he₂ hf₁ hf₂ p w hw hw₀
  linarith

/-- One quarter of the absolute difference between the two cross sums bounds the radius from below. -/
theorem equal_cross_sums_lower_bound [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℝ)
    {S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (hcomp : ∀ j : k, CompatibleWith (C j) S₀)
    (hab : a ≠ b) (hcd : c ≠ d)
    {f₁ f₂ g₁ g₂ : OrientedPair V}
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    (hg₁ : HasEndpoints g₁ a d) (hg₂ : HasEndpoints g₂ b c)
    (p : V → ℝ) (w : k → ℝ) :
    |q f₁ + q f₂ - q g₁ - q g₂| / 4 ≤
      ‖fun e : OrientedPair V => q e - realGaugeCutSum C p w e‖ := by
  have ⟨hac, had, hbc, hbd⟩ : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    rcases hsep with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · exact ⟨fun h => hc (h ▸ ha), fun h => hd (h ▸ ha),
        fun h => hc (h ▸ hb), fun h => hd (h ▸ hb)⟩
    · exact ⟨fun h => ha (h ▸ hc), fun h => ha (h ▸ hd),
        fun h => hb (h ▸ hc), fun h => hb (h ▸ hd)⟩
  have hdir :
      ∀ {u₁ u₂ v₁ v₂ : OrientedPair V} {x y : V},
        SeparatesQuartet S₀ a b x y → x ≠ y →
        a ≠ x → a ≠ y → b ≠ y →
        HasEndpoints u₁ a x → HasEndpoints u₂ b y →
        HasEndpoints v₁ a y → HasEndpoints v₂ b x →
        (q u₁ + q u₂ - q v₁ - q v₂) / 4 ≤
          ‖fun e : OrientedPair V => q e - realGaugeCutSum C p w e‖ := by
    intro u₁ u₂ v₁ v₂ x y hsep' hxy hax hay hby hu₁ hu₂ hv₁ hv₂
    have hu₂' : HasEndpoints u₂ y b := hasEndpoints_symm hu₂
    have hv₂' : HasEndpoints v₂ x b := hasEndpoints_symm hv₂
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
      pairs_distinct_of_vertices hax hay hab hxy hby.symm hu₁ hu₂' hv₁ hv₂'
    let z : OrientedPair V → ℚ := quartetDual u₁ u₂ v₁ v₂
    have hker : incidenceMatrix V *ᵥ z = 0 :=
      quartetDual_incidence_mulVec hax hay hab hxy hby.symm hu₁ hu₂' hv₁ hv₂'
    have hkerR : RationalOrbit.castMatrix (incidenceMatrix V) *ᵥ RationalOrbit.castVec z = 0 := by
      rw [← castVec_mulVec_rat, hker]
      funext v
      simp [RationalOrbit.castVec]
    have hl1R : ∑ e : OrientedPair V, |RationalOrbit.castVec z e| ≤ 1 := by
      rw [cast_l1_norm, quartetDual_l1_norm h12 h13 h14 h23 h24 h34]
      norm_num
    have hD0 : (RationalOrbit.castMatrix (cutMatrix C) *ᵥ w) ⬝ᵥ RationalOrbit.castVec z = 0 := by
      rw [show (RationalOrbit.castMatrix (cutMatrix C) *ᵥ w) ⬝ᵥ RationalOrbit.castVec z =
          w ⬝ᵥ ((RationalOrbit.castMatrix (cutMatrix C))ᵀ *ᵥ RationalOrbit.castVec z) by
        simpa [Matrix.transpose_transpose] using
          EqualityOrbit.dotProduct_transpose_mulVec (RationalOrbit.castMatrix (cutMatrix C))ᵀ w
            (RationalOrbit.castVec z)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcz : ((cutMatrix C)ᵀ *ᵥ z) j = 0 :=
        crossSumDual_cutMatrix_apply C hsep' hab hxy hu₁ hu₂ hv₁ hv₂ (hcomp j)
      have hcast :
          ((RationalOrbit.castMatrix (cutMatrix C))ᵀ *ᵥ RationalOrbit.castVec z) j =
            ((((cutMatrix C)ᵀ *ᵥ z) j : ℚ) : ℝ) := by
        simpa [RationalOrbit.castVec] using (congrFun (castVec_mulVec_rat (cutMatrix C)ᵀ z) j).symm
      rw [hcast, hcz, Rat.cast_zero, mul_zero]
    have hweak := OrbitMinimax.weak_duality (RationalOrbit.castMatrix (incidenceMatrix V))
      (q - RationalOrbit.castMatrix (cutMatrix C) *ᵥ w) (-p) (RationalOrbit.castVec z) hkerR hl1R
    have hrew :
        EqualityOrbit.reweight (RationalOrbit.castMatrix (incidenceMatrix V))
            (q - RationalOrbit.castMatrix (cutMatrix C) *ᵥ w) (-p) =
          fun e : OrientedPair V => q e - realGaugeCutSum C p w e := by
      rw [sub_realGaugeCutSum_eq_reweight]
      unfold EqualityOrbit.reweight
      abel
    rw [hrew, sub_dotProduct, hD0, sub_zero,
      quartetDual_dotProduct_real q h12 h13 h14 h23 h24 h34] at hweak
    exact hweak
  have hpos := hdir hsep hcd hac had hbd hf₁ hf₂ hg₁ hg₂
  have hneg := hdir (separatesQuartet_comm_right hsep) hcd.symm had hac hbc hg₁ hg₂ hf₁ hf₂
  have habs :
      |q f₁ + q f₂ - q g₁ - q g₂| / 4 =
        max ((q f₁ + q f₂ - q g₁ - q g₂) / 4) ((q g₁ + q g₂ - q f₁ - q f₂) / 4) := by
    rcases le_total 0 (q f₁ + q f₂ - q g₁ - q g₂) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]
    · rw [abs_of_nonpos h, max_eq_right (by linarith)]
      ring
  rw [habs]
  exact max_le hpos hneg

/-- An accepted certificate for a laminar family satisfies the reversal and equal-cross-sum bounds. -/
theorem laminar_certificate_obstructions [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ)
    (hcert : checkCutCertificate C q p w z r = true)
    (hlam : IsLaminar C)
    {a b c d : V} {j₀ : k} (hsep : SeparatesQuartet (C j₀) a b c d)
    {e₁ e₂ f₁ f₂ g₁ g₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    (hg₁ : HasEndpoints g₁ a d) (hg₂ : HasEndpoints g₂ b c) :
    (q e₁ + q e₂ - q f₁ - q f₂ + 2 * w j₀) / 4 ≤ r ∧
    |q f₁ + q f₂ - q g₁ - q g₂| / 4 ≤ r := by
  have hmargin := laminar_quartet_margin_oriented C q p w z r hcert hlam hsep he₁ he₂ hf₁ hf₂
  obtain ⟨_, hnorm, _, _, _, _, _, _⟩ := cut_certificate_exact_minimax C q p w z r hcert
  have hhab : a ≠ b := hasEndpoints_ne_endpoints he₁
  have hhcd : c ≠ d := hasEndpoints_ne_endpoints he₂
  have hcrossR := equal_cross_sums_lower_bound C (fun e => (q e : ℝ)) hsep
    (fun j => compatibleWith_of_isLaminar hlam j j₀) hhab hhcd hf₁ hf₂ hg₁ hg₂
    (-RationalOrbit.castVec p) (RationalOrbit.castVec w)
  rw [hnorm] at hcrossR
  have hcross : |q f₁ + q f₂ - q g₁ - q g₂| / 4 ≤ r := by
    have hcast :
        ((|q f₁ + q f₂ - q g₁ - q g₂| / 4 : ℚ) : ℝ) ≤ (r : ℝ) := by
      simpa using hcrossR
    exact_mod_cast hcast
  exact ⟨by linarith, hcross⟩

end ObstructionCertificates

section FourVertexMinimax

variable {k : Type*}

/-- Split `{0, 1}` that separates `0 1 | 2 3` on four vertices. -/
def split01 : Finset (Fin 4) := {0, 1}

/-- A cost function on oriented pairs of `Fin 4` is symmetric when opposite orientations have equal cost. -/
def IsSymmetric (q : OrientedPair (Fin 4) → ℝ) : Prop :=
  ∀ e : OrientedPair (Fin 4), q ⟨(e.1.2, e.1.1), e.2.symm⟩ = q e

private noncomputable def qMax (q : OrientedPair (Fin 4) → ℝ) (u v : Fin 4) (h : u ≠ v) : ℝ :=
  max (q (mkPair u v h)) (q (mkPair v u h.symm))

private noncomputable def qMin (q : OrientedPair (Fin 4) → ℝ) (u v : Fin 4) (h : u ≠ v) : ℝ :=
  min (q (mkPair u v h)) (q (mkPair v u h.symm))

private noncomputable def asymGap (q : OrientedPair (Fin 4) → ℝ) (u v : Fin 4) (h : u ≠ v) : ℝ :=
  |q (mkPair u v h) - q (mkPair v u h.symm)| / 2

/-- Maximum orientation asymmetry across the six vertex pairs of `Fin 4`. -/
noncomputable def fourVertexAsym (q : OrientedPair (Fin 4) → ℝ) : ℝ :=
  max (max (asymGap q 0 1 (by decide)) (asymGap q 2 3 (by decide)))
    (max (max (asymGap q 0 2 (by decide)) (asymGap q 1 3 (by decide)))
      (max (asymGap q 0 3 (by decide)) (asymGap q 1 2 (by decide))))

/-- Exact minimax radius on `Fin 4` for the split `{0, 1}` and minimum weight `w₀`. -/
noncomputable def quartetMinimax (q : OrientedPair (Fin 4) → ℝ) (w₀ : ℝ) : ℝ :=
  let s01p := qMax q 0 1 (by decide) + qMax q 2 3 (by decide)
  let s02p := qMax q 0 2 (by decide) + qMax q 1 3 (by decide)
  let s02m := qMin q 0 2 (by decide) + qMin q 1 3 (by decide)
  let s03p := qMax q 0 3 (by decide) + qMax q 1 2 (by decide)
  let s03m := qMin q 0 3 (by decide) + qMin q 1 2 (by decide)
  max (fourVertexAsym q)
    (max (max ((s01p - s02m + 2 * w₀) / 4) ((s01p - s03m + 2 * w₀) / 4))
      (max ((s02p - s03m) / 4) ((s03p - s02m) / 4)))

/-- Exact minimax radius on `Fin 4` for symmetric costs, the split `{0, 1}`, and minimum weight `w₀`. -/
noncomputable def quartetMinimaxSym (q : OrientedPair (Fin 4) → ℝ) (w₀ : ℝ) : ℝ :=
  let s01 := q (mkPair 0 1 (by decide)) + q (mkPair 2 3 (by decide))
  let s02 := q (mkPair 0 2 (by decide)) + q (mkPair 1 3 (by decide))
  let s03 := q (mkPair 0 3 (by decide)) + q (mkPair 1 2 (by decide))
  max (max ((s01 - s02 + 2 * w₀) / 4) ((s01 - s03 + 2 * w₀) / 4)) (|s02 - s03| / 4)

/-- For symmetric costs on `Fin 4`, `quartetMinimax` equals the three-term formula `quartetMinimaxSym`. -/
theorem quartetMinimax_eq_sym (q : OrientedPair (Fin 4) → ℝ) (hsym : IsSymmetric q) (w₀ : ℝ) :
    quartetMinimax q w₀ = quartetMinimaxSym q w₀ := by
  have hmax : ∀ (u v : Fin 4) (h : u ≠ v), qMax q u v h = q (mkPair u v h) := by
    intro u v h
    have heq : q (mkPair v u h.symm) = q (mkPair u v h) := hsym (mkPair u v h)
    simp [qMax, heq]
  have hmin : ∀ (u v : Fin 4) (h : u ≠ v), qMin q u v h = q (mkPair u v h) := by
    intro u v h
    have heq : q (mkPair v u h.symm) = q (mkPair u v h) := hsym (mkPair u v h)
    simp [qMin, heq]
  have hasym : ∀ (u v : Fin 4) (h : u ≠ v), asymGap q u v h = 0 := by
    intro u v h
    have heq : q (mkPair v u h.symm) = q (mkPair u v h) := hsym (mkPair u v h)
    simp [asymGap, heq]
  have hasym0 : fourVertexAsym q = 0 := by
    simp [fourVertexAsym, hasym]
  have habs :
      max ((q (mkPair 0 2 (by decide)) + q (mkPair 1 3 (by decide)) -
            (q (mkPair 0 3 (by decide)) + q (mkPair 1 2 (by decide)))) / 4)
          ((q (mkPair 0 3 (by decide)) + q (mkPair 1 2 (by decide)) -
            (q (mkPair 0 2 (by decide)) + q (mkPair 1 3 (by decide)))) / 4) =
        |q (mkPair 0 2 (by decide)) + q (mkPair 1 3 (by decide)) -
          (q (mkPair 0 3 (by decide)) + q (mkPair 1 2 (by decide)))| / 4 := by
    rcases le_total
        (q (mkPair 0 3 (by decide)) + q (mkPair 1 2 (by decide)))
        (q (mkPair 0 2 (by decide)) + q (mkPair 1 3 (by decide))) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
  unfold quartetMinimax quartetMinimaxSym
  simp only [hasym0, hmax, hmin, habs]
  exact max_eq_right (le_max_of_le_right (div_nonneg (abs_nonneg _) (by norm_num)))

private lemma split01_separates : SeparatesQuartet split01 0 1 2 3 := by
  left
  decide

private lemma cutSemimetric_eq_split01 {S : Finset (Fin 4)}
    (hsep : SeparatesQuartet S 0 1 2 3) (u v : Fin 4) :
    cutSemimetric S u v = cutSemimetric split01 u v := by
  rcases hsep with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    fin_cases u <;> fin_cases v <;>
    simp [cutSemimetric, split01, h0, h1, h2, h3]

private lemma exists_orientation_qMax (q : OrientedPair (Fin 4) → ℝ) (u v : Fin 4) (h : u ≠ v) :
    ∃ e : OrientedPair (Fin 4), HasEndpoints e u v ∧ q e = qMax q u v h := by
  unfold qMax
  rcases le_total (q (mkPair u v h)) (q (mkPair v u h.symm)) with hle | hle
  · exact ⟨mkPair v u h.symm, Or.inr ⟨rfl, rfl⟩, (max_eq_right hle).symm⟩
  · exact ⟨mkPair u v h, Or.inl ⟨rfl, rfl⟩, (max_eq_left hle).symm⟩

private lemma exists_orientation_qMin (q : OrientedPair (Fin 4) → ℝ) (u v : Fin 4) (h : u ≠ v) :
    ∃ e : OrientedPair (Fin 4), HasEndpoints e u v ∧ q e = qMin q u v h := by
  unfold qMin
  rcases le_total (q (mkPair u v h)) (q (mkPair v u h.symm)) with hle | hle
  · exact ⟨mkPair u v h, Or.inl ⟨rfl, rfl⟩, (min_eq_left hle).symm⟩
  · exact ⟨mkPair v u h.symm, Or.inr ⟨rfl, rfl⟩, (min_eq_right hle).symm⟩

private lemma asymGap_le_norm [Fintype k]
    (C : k → Finset (Fin 4)) (q : OrientedPair (Fin 4) → ℝ)
    (p : Fin 4 → ℝ) (w : k → ℝ) (u v : Fin 4) (h : u ≠ v) :
    asymGap q u v h ≤ ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ := by
  let e1 : OrientedPair (Fin 4) := mkPair u v h
  let e2 : OrientedPair (Fin 4) := mkPair v u h.symm
  have hgsym : realGaugeCutSum C p w e1 = realGaugeCutSum C p w e2 := by
    simp only [realGaugeCutSum, e1, e2, mkPair]
    have hsum :
        (∑ j : k, w j * (cutSemimetric (C j) u v : ℝ)) =
          ∑ j : k, w j * (cutSemimetric (C j) v u : ℝ) :=
      Finset.sum_congr rfl fun j _ => by rw [cutSemimetric_symm]
    rw [hsum]
    ring
  have h1 : |q e1 - realGaugeCutSum C p w e1| ≤
      ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e) e1
  have h2 : |q e2 - realGaugeCutSum C p w e2| ≤
      ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e) e2
  have htri : |q e1 - q e2| ≤
      |q e1 - realGaugeCutSum C p w e1| + |q e2 - realGaugeCutSum C p w e2| := by
    rw [show q e1 - q e2 =
        (q e1 - realGaugeCutSum C p w e1) - (q e2 - realGaugeCutSum C p w e2) by linarith [hgsym]]
    exact abs_sub _ _
  unfold asymGap
  linarith

private lemma quartetMinimax_lower_bound [Fintype k]
    (C : k → Finset (Fin 4)) (q : OrientedPair (Fin 4) → ℝ)
    (hcomp : ∀ j : k, CompatibleWith (C j) split01)
    {j₀ : k} (hsep₀ : SeparatesQuartet (C j₀) 0 1 2 3)
    (p : Fin 4 → ℝ) (w : k → ℝ) (hw : ∀ j : k, 0 ≤ w j)
    {w₀ : ℝ} (hw₀ : w₀ ≤ w j₀) :
    quartetMinimax q w₀ ≤ ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ := by
  obtain ⟨e01, he01, hq01⟩ := exists_orientation_qMax q 0 1 (by decide)
  obtain ⟨e23, he23, hq23⟩ := exists_orientation_qMax q 2 3 (by decide)
  obtain ⟨f02m, hf02m, hqf02m⟩ := exists_orientation_qMin q 0 2 (by decide)
  obtain ⟨f13m, hf13m, hqf13m⟩ := exists_orientation_qMin q 1 3 (by decide)
  obtain ⟨f03m, hf03m, hqf03m⟩ := exists_orientation_qMin q 0 3 (by decide)
  obtain ⟨f12m, hf12m, hqf12m⟩ := exists_orientation_qMin q 1 2 (by decide)
  obtain ⟨f02p, hf02p, hqf02p⟩ := exists_orientation_qMax q 0 2 (by decide)
  obtain ⟨f13p, hf13p, hqf13p⟩ := exists_orientation_qMax q 1 3 (by decide)
  obtain ⟨f03p, hf03p, hqf03p⟩ := exists_orientation_qMax q 0 3 (by decide)
  obtain ⟨f12p, hf12p, hqf12p⟩ := exists_orientation_qMax q 1 2 (by decide)
  have hrev1 :=
    quartet_mandatory_weight_lower_bound C q split01_separates hcomp hsep₀
      he01 he23 hf02m hf13m p w hw hw₀
  have hrev2 :=
    quartet_mandatory_weight_lower_bound C q (separatesQuartet_comm_right split01_separates) hcomp
      (separatesQuartet_comm_right hsep₀)
      he01 (hasEndpoints_symm he23)
      hf03m hf12m p w hw hw₀
  have hcross1 :=
    (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 4)).trans
      (equal_cross_sums_lower_bound C q split01_separates hcomp (by decide) (by decide)
        hf02p hf13p hf03m hf12m p w)
  have hcross2 :=
    (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 4)).trans
      (equal_cross_sums_lower_bound C q (separatesQuartet_comm_right split01_separates) hcomp
        (by decide) (by decide) hf03p hf12p hf02m hf13m p w)
  rw [hq01, hq23, hqf02m, hqf13m] at hrev1
  rw [hq01, hq23, hqf03m, hqf12m] at hrev2
  rw [hqf02p, hqf13p, hqf03m, hqf12m] at hcross1
  rw [hqf03p, hqf12p, hqf02m, hqf13m] at hcross2
  have hasym : fourVertexAsym q ≤ ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ :=
    max_le (max_le (asymGap_le_norm C q p w 0 1 (by decide))
        (asymGap_le_norm C q p w 2 3 (by decide)))
      (max_le (max_le (asymGap_le_norm C q p w 0 2 (by decide))
          (asymGap_le_norm C q p w 1 3 (by decide)))
        (max_le (asymGap_le_norm C q p w 0 3 (by decide))
          (asymGap_le_norm C q p w 1 2 (by decide))))
  unfold quartetMinimax
  refine max_le hasym (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · linarith
  · linarith
  · linarith
  · linarith

private lemma split_interval_sum {l₁ u₁ l₂ u₂ s : ℝ}
    (h1 : l₁ ≤ u₁) (h2 : l₂ ≤ u₂) (hlo : l₁ + l₂ ≤ s) (hhi : s ≤ u₁ + u₂) :
    ∃ x₁ x₂ : ℝ, l₁ ≤ x₁ ∧ x₁ ≤ u₁ ∧ l₂ ≤ x₂ ∧ x₂ ≤ u₂ ∧ x₁ + x₂ = s := by
  refine ⟨min u₁ (s - l₂), s - min u₁ (s - l₂), le_min h1 (by linarith), min_le_left _ _, ?_, ?_, ?_⟩
  · have h := min_le_right u₁ (s - l₂)
    linarith
  · rcases le_total u₁ (s - l₂) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  · ring

private lemma abs_sub_le_of_qMax_qMin {q : OrientedPair (Fin 4) → ℝ}
    {u v : Fin 4} {h : u ≠ v} {x r : ℝ}
    (hlo : qMax q u v h - r ≤ x) (hhi : x ≤ qMin q u v h + r) :
    |q (mkPair u v h) - x| ≤ r ∧ |q (mkPair v u h.symm) - x| ≤ r := by
  have h1 : q (mkPair u v h) ≤ qMax q u v h := le_max_left _ _
  have h2 : q (mkPair v u h.symm) ≤ qMax q u v h := le_max_right _ _
  have h3 : qMin q u v h ≤ q (mkPair u v h) := min_le_left _ _
  have h4 : qMin q u v h ≤ q (mkPair v u h.symm) := min_le_right _ _
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private lemma qMax_sub_qMin_eq_abs (q : OrientedPair (Fin 4) → ℝ) (u v : Fin 4) (h : u ≠ v) :
    qMax q u v h - qMin q u v h = |q (mkPair u v h) - q (mkPair v u h.symm)| := by
  unfold qMax qMin
  rcases le_total (q (mkPair u v h)) (q (mkPair v u h.symm)) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (by linarith)]

private lemma quartetMinimax_attainable [Fintype k]
    (C : k → Finset (Fin 4)) (q : OrientedPair (Fin 4) → ℝ)
    {j₀ : k} (hsep₀ : SeparatesQuartet (C j₀) 0 1 2 3)
    {w₀ : ℝ} (hw₀_nn : 0 ≤ w₀) :
    ∃ (p : Fin 4 → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧ w₀ ≤ w j₀ ∧
      ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ ≤ quartetMinimax q w₀ := by
  classical
  set r : ℝ := quartetMinimax q w₀
  have hr_asym : fourVertexAsym q ≤ r := le_max_left _ _
  have hgap_le : ∀ (u v : Fin 4) (h : u ≠ v), asymGap q u v h ≤ r →
      qMax q u v h - r ≤ qMin q u v h + r := by
    intro u v h hle
    have heq := qMax_sub_qMin_eq_abs q u v h
    unfold asymGap at hle
    linarith
  have h01_lu : qMax q 0 1 (by decide) - r ≤ qMin q 0 1 (by decide) + r :=
    hgap_le 0 1 (by decide) ((le_max_left _ _).trans ((le_max_left _ _).trans hr_asym))
  have h23_lu : qMax q 2 3 (by decide) - r ≤ qMin q 2 3 (by decide) + r :=
    hgap_le 2 3 (by decide) ((le_max_right _ _).trans ((le_max_left _ _).trans hr_asym))
  have h02_lu : qMax q 0 2 (by decide) - r ≤ qMin q 0 2 (by decide) + r :=
    hgap_le 0 2 (by decide) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hr_asym)))
  have h13_lu : qMax q 1 3 (by decide) - r ≤ qMin q 1 3 (by decide) + r :=
    hgap_le 1 3 (by decide) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hr_asym)))
  have h03_lu : qMax q 0 3 (by decide) - r ≤ qMin q 0 3 (by decide) + r :=
    hgap_le 0 3 (by decide) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr_asym)))
  have h12_lu : qMax q 1 2 (by decide) - r ≤ qMin q 1 2 (by decide) + r :=
    hgap_le 1 2 (by decide) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr_asym)))
  have hr_nn : 0 ≤ r := by
    have h0 : 0 ≤ asymGap q 0 1 (by decide) := div_nonneg (abs_nonneg _) (by norm_num)
    exact h0.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hr_asym))
  have hrev1 :
      (qMax q 0 1 (by decide) + qMax q 2 3 (by decide) -
        (qMin q 0 2 (by decide) + qMin q 1 3 (by decide)) + 2 * w₀) / 4 ≤ r :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hrev2 :
      (qMax q 0 1 (by decide) + qMax q 2 3 (by decide) -
        (qMin q 0 3 (by decide) + qMin q 1 2 (by decide)) + 2 * w₀) / 4 ≤ r :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hcross1 :
      (qMax q 0 2 (by decide) + qMax q 1 3 (by decide) -
        (qMin q 0 3 (by decide) + qMin q 1 2 (by decide))) / 4 ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcross2 :
      (qMax q 0 3 (by decide) + qMax q 1 2 (by decide) -
        (qMin q 0 2 (by decide) + qMin q 1 3 (by decide))) / 4 ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let U : ℝ :=
    min ((qMin q 0 2 (by decide) + r) + (qMin q 1 3 (by decide) + r))
      ((qMin q 0 3 (by decide) + r) + (qMin q 1 2 (by decide) + r))
  have hU_02_lo : (qMax q 0 2 (by decide) - r) + (qMax q 1 3 (by decide) - r) ≤ U :=
    le_min (by linarith) (by linarith)
  have hU_02_hi : U ≤ (qMin q 0 2 (by decide) + r) + (qMin q 1 3 (by decide) + r) :=
    min_le_left _ _
  have hU_03_lo : (qMax q 0 3 (by decide) - r) + (qMax q 1 2 (by decide) - r) ≤ U :=
    le_min (by linarith) (by linarith)
  have hU_03_hi : U ≤ (qMin q 0 3 (by decide) + r) + (qMin q 1 2 (by decide) + r) :=
    min_le_right _ _
  let S : ℝ := min ((qMin q 0 1 (by decide) + r) + (qMin q 2 3 (by decide) + r)) (U - 2 * w₀)
  have hS_lo : (qMax q 0 1 (by decide) - r) + (qMax q 2 3 (by decide) - r) ≤ S := by
    refine le_min (by linarith) ?_
    have h1 : (qMax q 0 1 (by decide) - r) + (qMax q 2 3 (by decide) - r) + 2 * w₀ ≤ U :=
      le_min (by linarith) (by linarith)
    linarith
  have hS_hi : S ≤ (qMin q 0 1 (by decide) + r) + (qMin q 2 3 (by decide) + r) := min_le_left _ _
  have hS_U : S ≤ U - 2 * w₀ := min_le_right _ _
  let t : ℝ := (U - S) / 2
  have ht_ge : w₀ ≤ t := by
    dsimp only [t]
    linarith
  obtain ⟨A01, A23, hA01_lo, hA01_hi, hA23_lo, hA23_hi, hA_sum⟩ :=
    split_interval_sum h01_lu h23_lu hS_lo hS_hi
  obtain ⟨B02, B13, hB02_lo, hB02_hi, hB13_lo, hB13_hi, hB02_sum⟩ :=
    split_interval_sum h02_lu h13_lu hU_02_lo hU_02_hi
  obtain ⟨B03, B12, hB03_lo, hB03_hi, hB12_lo, hB12_hi, hB03_sum⟩ :=
    split_interval_sum h03_lu h12_lu hU_03_lo hU_03_hi
  let p : Fin 4 → ℝ :=
    ![(A01 + B02 - B12) / 2, (A01 - B02 + B12) / 2,
      (-A01 + B02 + B12) / 2 - t, (-A01 + B03 + B13) / 2 - t]
  let w : k → ℝ := fun j => if j = j₀ then t else 0
  have hw_nn : ∀ j : k, 0 ≤ w j := by
    intro j
    by_cases hj : j = j₀
    · simp only [w, if_pos hj]
      linarith
    · simp [w, hj]
  have hw_j0 : w₀ ≤ w j₀ := by
    simpa [w] using ht_ge
  refine ⟨p, w, hw_nn, hw_j0, ?_⟩
  rw [pi_norm_le_iff_of_nonneg hr_nn]
  intro e
  rw [Real.norm_eq_abs]
  have hgauge :
      realGaugeCutSum C p w e = t * (cutSemimetric split01 e.1.1 e.1.2 : ℝ) + p e.1.1 + p e.1.2 := by
    unfold realGaugeCutSum
    have hsum :
        (∑ j : k, w j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ)) =
          t * (cutSemimetric (C j₀) e.1.1 e.1.2 : ℝ) := by
      have hterm :
          ∀ j : k,
            w j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ) =
              if j = j₀ then t * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ) else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [w, hj]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, cutSemimetric_eq_split01 hsep₀]
  rw [hgauge]
  have ⟨h01_a, h01_b⟩ := abs_sub_le_of_qMax_qMin hA01_lo hA01_hi
  have ⟨h23_a, h23_b⟩ := abs_sub_le_of_qMax_qMin hA23_lo hA23_hi
  have ⟨h02_a, h02_b⟩ := abs_sub_le_of_qMax_qMin hB02_lo hB02_hi
  have ⟨h13_a, h13_b⟩ := abs_sub_le_of_qMax_qMin hB13_lo hB13_hi
  have ⟨h03_a, h03_b⟩ := abs_sub_le_of_qMax_qMin hB03_lo hB03_hi
  have ⟨h12_a, h12_b⟩ := abs_sub_le_of_qMax_qMin hB12_lo hB12_hi
  have hp01 : p 0 + p 1 = A01 := by simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
  have hp23 : p 2 + p 3 = A23 := by
    have hval : p 2 + p 3 = (-A01 + B02 + B12) / 2 - t + ((-A01 + B03 + B13) / 2 - t) := by
      simp [p]
    dsimp only [t] at hval
    linarith
  have hp02 : t + p 0 + p 2 = B02 := by simp [p]; ring
  have hp12 : t + p 1 + p 2 = B12 := by simp [p]; ring
  have hp03 : t + p 0 + p 3 = B03 := by
    have hval : t + p 0 + p 3 = t + (A01 + B02 - B12) / 2 + ((-A01 + B03 + B13) / 2 - t) := by
      simp [p]
    linarith
  have hp13 : t + p 1 + p 3 = B13 := by
    have hval : t + p 1 + p 3 = t + (A01 - B02 + B12) / 2 + ((-A01 + B03 + B13) / 2 - t) := by
      simp [p]
    linarith
  rcases e with ⟨⟨u, v⟩, huv⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · simpa [mkPair, cutSemimetric, split01, hp01] using h01_a
  · simpa [mkPair, cutSemimetric, split01, hp02] using h02_a
  · simpa [mkPair, cutSemimetric, split01, hp03] using h03_a
  · simpa [mkPair, cutSemimetric, split01, add_comm (p 1) (p 0), hp01] using h01_b
  · exact absurd rfl huv
  · simpa [mkPair, cutSemimetric, split01, hp12] using h12_a
  · simpa [mkPair, cutSemimetric, split01, hp13] using h13_a
  · simpa [mkPair, cutSemimetric, split01, show t + p 2 + p 0 = B02 by linarith [hp02]] using h02_b
  · simpa [mkPair, cutSemimetric, split01, show t + p 2 + p 1 = B12 by linarith [hp12]] using h12_b
  · exact absurd rfl huv
  · simpa [mkPair, cutSemimetric, split01, hp23] using h23_a
  · simpa [mkPair, cutSemimetric, split01, show t + p 3 + p 0 = B03 by linarith [hp03]] using h03_b
  · simpa [mkPair, cutSemimetric, split01, show t + p 3 + p 1 = B13 by linarith [hp13]] using h13_b
  · simpa [mkPair, cutSemimetric, split01, add_comm (p 3) (p 2), hp23] using h23_b
  · exact absurd rfl huv

/-- Exact minimax radius on four vertices with a mandatory split of weight `w j₀ ≥ w₀`. -/
theorem four_vertex_exact_minimax [Fintype k]
    (C : k → Finset (Fin 4)) (q : OrientedPair (Fin 4) → ℝ)
    (hcomp : ∀ j : k, CompatibleWith (C j) split01)
    {j₀ : k} (hsep₀ : SeparatesQuartet (C j₀) 0 1 2 3)
    {w₀ : ℝ} (hw₀_nn : 0 ≤ w₀) :
    (∀ (p : Fin 4 → ℝ) (w : k → ℝ), (∀ j : k, 0 ≤ w j) → w₀ ≤ w j₀ →
      quartetMinimax q w₀ ≤ ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖) ∧
    (∃ (p : Fin 4 → ℝ) (w : k → ℝ), (∀ j : k, 0 ≤ w j) ∧ w₀ ≤ w j₀ ∧
      ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ = quartetMinimax q w₀) ∧
    sInf { v : ℝ | ∃ (p : Fin 4 → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧ w₀ ≤ w j₀ ∧
      v = ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ } =
      quartetMinimax q w₀ := by
  have hlb :
      ∀ (p : Fin 4 → ℝ) (w : k → ℝ), (∀ j : k, 0 ≤ w j) → w₀ ≤ w j₀ →
        quartetMinimax q w₀ ≤ ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ :=
    fun p w hw hw₀ => quartetMinimax_lower_bound C q hcomp hsep₀ p w hw hw₀
  obtain ⟨p, w, hw, hw₀, hub⟩ := quartetMinimax_attainable C q hsep₀ hw₀_nn
  have heq : ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ = quartetMinimax q w₀ :=
    le_antisymm hub (hlb p w hw hw₀)
  have hinf :
      sInf { v : ℝ | ∃ (p' : Fin 4 → ℝ) (w' : k → ℝ),
        (∀ j : k, 0 ≤ w' j) ∧ w₀ ≤ w' j₀ ∧
        v = ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p' w' e‖ } =
        quartetMinimax q w₀ := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨p, w, hw, hw₀, heq.symm⟩
      rintro v ⟨p', w', _, _, rfl⟩
      exact norm_nonneg _
    · refine le_csInf ⟨quartetMinimax q w₀, p, w, hw, hw₀, heq.symm⟩ ?_
      rintro v ⟨p', w', hw', hw₀', rfl⟩
      exact hlb p' w' hw' hw₀'
  exact ⟨hlb, ⟨p, w, hw, hw₀, heq⟩, hinf⟩

/-- Exact minimax formula on `Fin 4` for symmetric costs with quartet reversals and the equal-cross-sums obstruction. -/
theorem four_vertex_exact_minimax_sym [Fintype k]
    (C : k → Finset (Fin 4)) (q : OrientedPair (Fin 4) → ℝ)
    (hsym : IsSymmetric q)
    (hcomp : ∀ j : k, CompatibleWith (C j) split01)
    {j₀ : k} (hsep₀ : SeparatesQuartet (C j₀) 0 1 2 3)
    {w₀ : ℝ} (hw₀_nn : 0 ≤ w₀) :
    sInf { v : ℝ | ∃ (p : Fin 4 → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧ w₀ ≤ w j₀ ∧
      v = ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ } =
      quartetMinimaxSym q w₀ := by
  rw [← quartetMinimax_eq_sym q hsym w₀]
  exact (four_vertex_exact_minimax C q hcomp hsep₀ hw₀_nn).2.2

/-- Exact minimax radius for compatible cuts on four vertices with zero minimum split weight. -/
theorem four_vertex_exact_minimax_nonneg [Fintype k]
    (C : k → Finset (Fin 4)) (q : OrientedPair (Fin 4) → ℝ)
    (hcomp : ∀ j : k, CompatibleWith (C j) split01)
    {j₀ : k} (hsep₀ : SeparatesQuartet (C j₀) 0 1 2 3) :
    sInf { v : ℝ | ∃ (p : Fin 4 → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧
      v = ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ } =
      quartetMinimax q 0 := by
  have hset :
      { v : ℝ | ∃ (p : Fin 4 → ℝ) (w : k → ℝ),
        (∀ j : k, 0 ≤ w j) ∧
        v = ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ } =
      { v : ℝ | ∃ (p : Fin 4 → ℝ) (w : k → ℝ),
        (∀ j : k, 0 ≤ w j) ∧ (0 : ℝ) ≤ w j₀ ∧
        v = ‖fun e : OrientedPair (Fin 4) => q e - realGaugeCutSum C p w e‖ } := by
    ext v
    constructor
    · rintro ⟨p, w, hw, rfl⟩
      exact ⟨p, w, hw, hw j₀, rfl⟩
    · rintro ⟨p, w, hw, _, rfl⟩
      exact ⟨p, w, hw, rfl⟩
  rw [hset]
  exact (four_vertex_exact_minimax C q hcomp hsep₀ le_rfl).2.2

end FourVertexMinimax

end CutSupport

#print axioms CutSupport.compatibleWith_of_isLaminar
#print axioms CutSupport.quartetDual_support
#print axioms CutSupport.quartetDual_ncard_support
#print axioms CutSupport.quartetDual_l1_norm
#print axioms CutSupport.quartetDual_dotProduct
#print axioms CutSupport.quartetDual_dotProduct_real
#print axioms CutSupport.quartetDual_incidence_mulVec
#print axioms CutSupport.quartetDual_cutMatrix_apply
#print axioms CutSupport.quartetDual_feasible
#print axioms CutSupport.crossSumDual_cutMatrix_apply
#print axioms CutSupport.quartet_reversal_lower_bound
#print axioms CutSupport.compatible_split_incompatibility
#print axioms CutSupport.quartet_mandatory_weight_lower_bound
#print axioms CutSupport.laminar_split_incompatibility
#print axioms CutSupport.equal_cross_sums_lower_bound
#print axioms CutSupport.laminar_certificate_obstructions
#print axioms CutSupport.quartetMinimax_eq_sym
#print axioms CutSupport.four_vertex_exact_minimax
#print axioms CutSupport.four_vertex_exact_minimax_sym
#print axioms CutSupport.four_vertex_exact_minimax_nonneg
