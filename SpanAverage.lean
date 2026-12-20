import FreeSpan

/-!
# A strict bound for two independent subsets

Pair each subset with its complement. Apply the bound on the sum to each set.
One strict inequality gives a strict inequality for the mean.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {D : Finset E}

omit [Fintype E] in
private lemma sum_powerset_compl (A : Finset E) (f : Finset E → ℕ) :
    ∑ S ∈ A.powerset, f (A \ S) = ∑ S ∈ A.powerset, f S := by
  refine sum_bij (fun S _ => A \ S) ?_ ?_ ?_ ?_
  · intro S _
    exact mem_powerset.mpr sdiff_subset
  · intro S₁ h₁ S₂ h₂ heq
    have h : A \ (A \ S₁) = A \ (A \ S₂) := congrArg (A \ ·) heq
    rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h₁),
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp h₂)] at h
  · intro S hS
    exact ⟨A \ S, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)⟩
  · intro _ _
    rfl

omit [Fintype E] in
/-- Show that the sum on `A.powerset` and `B.powerset` is less than the limit from complement pairs. -/
theorem mean_two_halves {A B : Finset E} (m : Finset E → ℕ)
    (hr : ∀ S ⊆ A, ∀ T ⊆ B,
      m (S ∪ T) + m (S ∪ (B \ T)) ≤ m S + m B)
    (hl : ∀ S ⊆ A, m S + m (A \ S) ≤ m ∅ + m A)
    (hs : ∃ S ⊆ A, ∃ T ⊆ B,
      m (S ∪ T) + m (S ∪ (B \ T)) < m S + m B) :
    4 * (∑ S ∈ A.powerset, ∑ T ∈ B.powerset, (m (S ∪ T) : ℝ)) <
      2 ^ (A.card + B.card) * ((m ∅ : ℝ) + m A + 2 * m B) := by
  have hnat :
      4 * (∑ S ∈ A.powerset, ∑ T ∈ B.powerset, m (S ∪ T)) <
        2 ^ (A.card + B.card) * (m ∅ + m A + 2 * m B) := by
    obtain ⟨S₀, hS₀, T₀, hT₀, hlt₀⟩ := hs
    have houter_lt :
        2 * ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, m (S ∪ T) <
          2 ^ B.card * ∑ S ∈ A.powerset, (m S + m B) := by
      have hdouble (S : Finset E) :
          2 * ∑ T ∈ B.powerset, m (S ∪ T) =
            ∑ T ∈ B.powerset, (m (S ∪ T) + m (S ∪ (B \ T))) := by
        rw [two_mul, sum_add_distrib, sum_powerset_compl B (fun T => m (S ∪ T))]
      have hc (S : Finset E) :
          2 ^ B.card * (m S + m B) = ∑ _ ∈ B.powerset, (m S + m B) := by simp
      rw [mul_sum, mul_sum]
      simp_rw [hdouble, hc]
      refine sum_lt_sum (fun S hS => sum_le_sum fun T hT =>
        hr S (mem_powerset.mp hS) T (mem_powerset.mp hT)) ⟨S₀, mem_powerset.mpr hS₀,?_⟩
      exact sum_lt_sum (fun T hT => hr S₀ hS₀ T (mem_powerset.mp hT))
        ⟨T₀, mem_powerset.mpr hT₀, hlt₀⟩
    have hleft :
        2 * ∑ S ∈ A.powerset, m S ≤ 2 ^ A.card * (m ∅ + m A) := by
      calc
        2 * ∑ S ∈ A.powerset, m S
            = ∑ S ∈ A.powerset, (m S + m (A \ S)) := by
              rw [two_mul, sum_add_distrib, sum_powerset_compl A m]
        _ ≤ ∑ _S ∈ A.powerset, (m ∅ + m A) :=
            sum_le_sum fun S hS => hl S (mem_powerset.mp hS)
        _ = 2 ^ A.card * (m ∅ + m A) := by
            simp [card_powerset]
    have hA :
        2 * ∑ S ∈ A.powerset, (m S + m B) ≤ 2 ^ A.card * (m ∅ + m A + 2 * m B) := by
      rw [sum_add_distrib, mul_add]
      have hconst : 2 * ∑ _S ∈ A.powerset, m B = 2 ^ A.card * (2 * m B) := by
        simp [card_powerset]; ring
      rw [hconst, mul_add]
      exact Nat.add_le_add_right hleft _
    calc
      4 * ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, m (S ∪ T)
          = 2 * (2 * ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, m (S ∪ T)) := by ring
      _ < 2 * (2 ^ B.card * ∑ S ∈ A.powerset, (m S + m B)) :=
          Nat.mul_lt_mul_of_pos_left houter_lt (by decide)
      _ = 2 ^ B.card * (2 * ∑ S ∈ A.powerset, (m S + m B)) := by ring
      _ ≤ 2 ^ B.card * (2 ^ A.card * (m ∅ + m A + 2 * m B)) :=
          Nat.mul_le_mul_left _ hA
      _ = 2 ^ (A.card + B.card) * (m ∅ + m A + 2 * m B) := by
          rw [pow_add]; ring
  exact_mod_cast hnat

#print axioms mean_two_halves

/-- On two disjoint sets, each pair of patterns has the same probability. -/
theorem pattern_mean [Nonempty V] {w : Finset E → ℝ}
    {A B : Finset E} (hw : VoidLaw g w)
    (hc : Joins g (univ \ (A ∪ B)) univ) (hl : ∀ e ∈ A ∪ B, (g e).1 ≠ (g e).2)
    (hd : Disjoint A B) (f : Finset E → ℝ) :
    ∑ X, w X * f (X ∩ (A ∪ B)) =
      (∑ S ∈ A.powerset, ∑ T ∈ B.powerset, f (S ∪ T)) / 2 ^ (A.card + B.card) := by
  classical
  let p := fun X : Finset E => (X ∩ A, X ∩ B)
  have hp : ∀ X ∈ univ, p X ∈ A.powerset ×ˢ B.powerset :=
    fun _ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  rw [← sum_fiberwise_of_maps_to hp, sum_product, sum_div]
  refine sum_congr rfl fun S hs => ?_
  rw [sum_div]
  refine sum_congr rfl fun T ht => ?_
  have hS := mem_powerset.mp hs
  have hT := mem_powerset.mp ht
  have hm := mass_free_pattern hw hc hl (union_subset_union hS hT)
  rw [card_union_of_disjoint hd] at hm
  rw [div_eq_mul_one_div, ← hm, mass, mul_sum, sum_filter]
  refine sum_congr rfl fun X _ => ?_
  have hi : X ∩ (A ∪ B) = S ∪ T ↔ X ∩ A = S ∧ X ∩ B = T := by
    constructor
    · intro h
      have h₁ := congrArg (fun R => R ∩ A) h
      have h₂ := congrArg (fun R => R ∩ B) h
      have hSA := inter_eq_left.mpr hS
      have hTB := inter_eq_left.mpr hT
      have hTA := disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hT)
      have hSB := disjoint_iff_inter_eq_empty.mp (hd.mono_left hS)
      simpa only [inter_assoc, union_inter_distrib_right, hSA, hTB, hTA, hSB,
        inter_self, disjoint_iff_inter_eq_empty.mp hd,
        disjoint_iff_inter_eq_empty.mp hd.symm, union_empty, empty_union]
        using And.intro h₁ h₂
    · rintro ⟨h₁,h₂⟩
      rw [inter_union_distrib_left, h₁, h₂]
  simp only [p, Prod.mk.injEq, ← hi]
  by_cases h : X ∩ (A ∪ B) = S ∪ T
  · rw [if_pos h, if_pos h, h, mul_comm]
  · rw [if_neg h, if_neg h, mul_zero]

#print axioms pattern_mean

private theorem halves [Nonempty V] (ha : Connected g univ)
    (D B T : Finset E) (ht : T ⊆ B) :
    (clusters g (D ∪ T) univ).parts.card + (clusters g (D ∪ (B \ T)) univ).parts.card ≤
      (clusters g D univ).parts.card + (clusters g (D ∪ B) univ).parts.card := by
  have h := parts_union ha D T (B \ T)
  rw [union_sdiff_self_eq_union, union_eq_right.mpr ht,
    disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right, union_empty, add_comm] at h
  omega

/-- The mean decrease in the count is strictly less than one quarter of the full decrease. -/
theorem span_gain [Nonempty V] (ha : Connected g univ) {w : Finset E → ℝ}
    (hw : VoidLaw g w) {A B F : Finset E}
    (hc : Joins g (univ \ (A ∪ B)) univ) (hl : ∀ e ∈ A ∪ B, (g e).1 ≠ (g e).2)
    (hd : Disjoint A B) (haF : A ⊆ F) (hbF : B ⊆ F)
    (hA : (clusters g (D ∪ A) univ).parts.card = (clusters g (D ∪ F) univ).parts.card)
    (hB : (clusters g (D ∪ B) univ).parts.card = (clusters g (D ∪ F) univ).parts.card)
    {e : E} (he : e ∈ A) {T : Finset E} (ht : T ⊆ B)
    (h₁ : (clusters g (insert e (D ∪ T)) univ).parts.card <
      (clusters g (D ∪ T) univ).parts.card)
    (h₂ : (clusters g (insert e (D ∪ (B \ T))) univ).parts.card <
      (clusters g (D ∪ (B \ T)) univ).parts.card) :
    4 * (∑ X, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) -
      (clusters g (X ∪ (D ∪ F)) univ).parts.card)) <
        ((clusters g D univ).parts.card : ℝ) - (clusters g (D ∪ F) univ).parts.card := by
  let m := fun S => (clusters g (D ∪ S) univ).parts.card
  have hr (S) (_hs : S ⊆ A) (U) (hu : U ⊆ B) :
      m (S ∪ U) + m (S ∪ (B \ U)) ≤ m S + m B := by
    have h := halves ha (D ∪ S) B U hu
    have hx := clusters_mono (g := g) (U := univ)
      (union_subset_union (Subset.rfl : D ⊆ D) (subset_union_right : B ⊆ S ∪ B))
    simp only [union_assoc] at h
    exact h.trans (Nat.add_le_add_left hx _)
  have hleft (S) (hs : S ⊆ A) : m S + m (A \ S) ≤ m ∅ + m A := by
    simpa only [m, union_empty] using halves ha D A S hs
  have hstrict : ∃ S ⊆ A, ∃ U ⊆ B, m (S ∪ U) + m (S ∪ (B \ U)) < m S + m B := by
    refine ⟨{e}, singleton_subset_iff.mpr he,T,ht,?_⟩
    obtain ⟨Z, hz, hz'⟩ := parts_extension ha (D ∪ {e})
    rw [union_assoc] at hz
    have hh := (parts_completion ha hz).trans
      (Nat.add_le_add_right (card_union_le {e} Z) _)
    have ht' := halves ha D B T ht
    have heq (U : Finset E) : {e} ∪ U = insert e U := by ext; simp
    simp only [m, heq, union_insert, card_singleton] at hh ⊢
    omega
  have hsum := mean_two_halves m hr hleft hstrict
  have hm : 4 * (∑ X, w X * (m (X ∩ (A ∪ B)) : ℝ)) <
      (m ∅ : ℝ) + m A + 2 * m B := by
    rw [pattern_mean hw hc hl hd (fun U => (m U : ℝ)), ← mul_div_assoc,
      div_lt_iff₀ (by positivity),mul_comm ((m ∅ : ℝ) + m A + 2 * m B)]
    exact hsum
  have hbound (X : Finset E) : (clusters g (X ∪ D) univ).parts.card + m F ≤
      (clusters g (X ∪ (D ∪ F)) univ).parts.card + m (X ∩ (A ∪ B)) := by
    have hu := parts_union ha D X F
    have hi := clusters_mono (g := g) (U := univ)
      (union_subset_union (Subset.rfl : D ⊆ D)
        (inter_subset_inter (Subset.rfl : X ⊆ X) (union_subset haF hbF)))
    rw [union_comm X D, union_left_comm X D F]
    exact hu.trans (Nat.add_le_add_left hi _)
  have hsum' : (∑ X, w X * (((clusters g (X ∪ D) univ).parts.card : ℝ) -
      (clusters g (X ∪ (D ∪ F)) univ).parts.card)) ≤
      ∑ X, w X * ((m (X ∩ (A ∪ B)) : ℝ) - m F) := by
    refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (hw.1 X)
    have hi : ((clusters g (X ∪ D) univ).parts.card : ℝ) + m F ≤
        (clusters g (X ∪ (D ∪ F)) univ).parts.card + (m (X ∩ (A ∪ B)) : ℝ) := by
      exact_mod_cast hbound X
    linarith only [hi]
  simp_rw [mul_sub] at hsum'
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hw.2.1, one_mul] at hsum'
  simp only [m, union_empty, hA, hB] at hm hsum'
  simp_rw [mul_sub, sum_sub_distrib]
  linarith only [hsum',hm]

#print axioms span_gain


end
end RailBridge.Uniform
