import TerminalChains

/-!
A matching `S` gives an involution `σ` that connects each covered vertex to its mate.
Each free vertex `u` obeys `σ u = u`.
A symmetric nonnegative matrix `X` has row sums equal to `1` and value `1` on `S`.
For this `X`, each row sum on `free S univ` is equal to `1` for each `u ∈ free S univ`.
For each `f : V → Bool`, the cut sum of `X` is equal to the free cut sum plus the number of vertices `v` with `f v ≠ f (σ v)`.
-/

namespace TerminalChains
open Finset OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma mate_unique {S : Finset (V × V)} (h : IsMatching S) {u w₁ w₂ : V}
    (h₁ : (u, w₁) ∈ S ∨ (w₁, u) ∈ S) (h₂ : (u, w₂) ∈ S ∨ (w₂, u) ∈ S) : w₁ = w₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · rcases h.2 (u, w₁) h₁ (u, w₂) h₂ (Or.inl rfl) with hEq | hEq
    · exact (Prod.mk.inj hEq).2
    · exact absurd (Prod.mk.inj hEq).1 (h.1 (u, w₂) h₂)
  · rcases h.2 (u, w₁) h₁ (w₂, u) h₂ (Or.inr (Or.inl rfl)) with hEq | hEq
    · exact absurd (Prod.mk.inj hEq).1.symm (h.1 (w₂, u) h₂)
    · exact (Prod.mk.inj hEq).2
  · rcases h.2 (w₁, u) h₁ (u, w₂) h₂ (Or.inr (Or.inr (Or.inl rfl))) with hEq | hEq
    · exact absurd (Prod.mk.inj hEq).1 (h.1 (w₁, u) h₁)
    · exact (Prod.mk.inj hEq).1
  · rcases h.2 (w₁, u) h₁ (w₂, u) h₂ (Or.inr (Or.inr (Or.inr rfl))) with hEq | hEq
    · exact (Prod.mk.inj hEq).1
    · exact absurd (Prod.mk.inj hEq).2.symm (h.1 (w₂, u) h₂)

omit [Fintype V] [DecidableEq V] in
private lemma entry_eq_one {S : Finset (V × V)} {X : V → V → ℝ}
    (hsym : ∀ u v, X u v = X v u)
    (hone : ∀ e ∈ S, X e.1 e.2 = 1)
    {u w : V} (huw : (u, w) ∈ S ∨ (w, u) ∈ S) : X u w = 1 := by
  rcases huw with h | h
  · exact hone (u, w) h
  · rw [hsym u w]
    exact hone (w, u) h

private lemma entry_eq_zero_of_ne_mate {S : Finset (V × V)} {X : V → V → ℝ}
    (hsym : ∀ u v, X u v = X v u)
    (hrow : ∀ u, ∑ v, X u v = 1)
    (hnn : ∀ u v, 0 ≤ X u v)
    (hone : ∀ e ∈ S, X e.1 e.2 = 1)
    {u w v : V} (huw : (u, w) ∈ S ∨ (w, u) ∈ S) (hvw : v ≠ w) : X u v = 0 := by
  have h1 : X u w = 1 := entry_eq_one hsym hone huw
  have hsum : X u w + ∑ x ∈ univ.erase w, X u x = 1 := by
    rw [add_sum_erase univ (fun x => X u x) (mem_univ w), hrow u]
  have herase : ∑ x ∈ univ.erase w, X u x = 0 := by linarith
  exact (sum_eq_zero_iff_of_nonneg fun x _ => hnn u x).mp herase v
    (mem_erase.mpr ⟨hvw, mem_univ v⟩)

private lemma entry_eq_zero_of_free_covered {S : Finset (V × V)} {X : V → V → ℝ}
    (hsym : ∀ u v, X u v = X v u)
    (hrow : ∀ u, ∑ v, X u v = 1)
    (hnn : ∀ u v, 0 ≤ X u v)
    (hone : ∀ e ∈ S, X e.1 e.2 = 1)
    {u v : V} (hu : u ∈ free S univ) (hv : v ∈ covered S) : X u v = 0 := by
  have hu' : u ∉ covered S := (mem_sdiff.mp hu).2
  obtain ⟨w, hw⟩ := mem_covered.mp hv
  have hw_cov : w ∈ covered S := mem_covered.mpr ⟨v, hw.symm⟩
  have huw : u ≠ w := fun h => hu' (h ▸ hw_cov)
  rw [hsym u v]
  exact entry_eq_zero_of_ne_mate hsym hrow hnn hone hw huw

/-- Each matching `S` gives an involution `σ` with `σ e.1 = e.2` on `S` and `σ u = u` on `free S univ`. -/
theorem exists_mate_involution {S : Finset (V × V)} (h : IsMatching S) :
    ∃ σ : V → V,
      Function.Involutive σ ∧
      (∀ e ∈ S, σ e.1 = e.2) ∧
      (∀ u, σ u = u ↔ u ∈ free S univ) ∧
      (∀ u ∈ covered S, (u, σ u) ∈ S ∨ (σ u, u) ∈ S) := by
  classical
  let σ : V → V := fun u =>
    if hu : ∃ w, (u, w) ∈ S ∨ (w, u) ∈ S then Classical.choose hu else u
  have hσ_eq : ∀ {u w : V}, ((u, w) ∈ S ∨ (w, u) ∈ S) → σ u = w := by
    intro u w huw
    have hu : ∃ x, (u, x) ∈ S ∨ (x, u) ∈ S := ⟨w, huw⟩
    change (if h' : ∃ x, (u, x) ∈ S ∨ (x, u) ∈ S then Classical.choose h' else u) = w
    rw [dif_pos hu]
    exact mate_unique h (Classical.choose_spec hu) huw
  have hcov : ∀ u ∈ covered S, (u, σ u) ∈ S ∨ (σ u, u) ∈ S := by
    intro u hu
    have hex : ∃ w, (u, w) ∈ S ∨ (w, u) ∈ S := mem_covered.mp hu
    simpa [σ, hex] using Classical.choose_spec hex
  refine ⟨σ, ?_, ?_, ?_, hcov⟩
  · intro u
    by_cases hu : u ∈ covered S
    · exact hσ_eq (hcov u hu).symm
    · have hnot : ¬ ∃ w, (u, w) ∈ S ∨ (w, u) ∈ S := fun hex => hu (mem_covered.mpr hex)
      have hfix : σ u = u := by simp [σ, hnot]
      rw [hfix, hfix]
  · intro e he
    exact hσ_eq (Or.inl he)
  · intro u
    constructor
    · intro hfix
      refine mem_sdiff.mpr ⟨mem_univ u, ?_⟩
      intro hu
      rcases hcov u hu with h1 | h1
      · exact h.1 (u, σ u) h1 hfix.symm
      · exact h.1 (σ u, u) h1 hfix
    · intro hu
      have hnot : ¬ ∃ w, (u, w) ∈ S ∨ (w, u) ∈ S :=
        fun hex => (mem_sdiff.mp hu).2 (mem_covered.mpr hex)
      simp [σ, hnot]

/-- On `free S univ`, each row sum of `X` on `free S univ` is equal to `1`. -/
theorem free_row_sum {S : Finset (V × V)} {X : V → V → ℝ}
    (hsym : ∀ u v, X u v = X v u)
    (hrow : ∀ u, ∑ v, X u v = 1)
    (hnn : ∀ u v, 0 ≤ X u v)
    (hone : ∀ e ∈ S, X e.1 e.2 = 1) :
    ∀ u ∈ free S univ, ∑ v ∈ free S univ, X u v = 1 := by
  intro u hu
  rw [← hrow u]
  refine sum_subset (subset_univ (free S univ)) ?_
  intro v _ hv
  have hv_cov : v ∈ covered S := by
    by_contra hnot
    exact hv (mem_sdiff.mpr ⟨mem_univ v, hnot⟩)
  exact entry_eq_zero_of_free_covered hsym hrow hnn hone hu hv_cov

/-- The cut sum of `X` is equal to the free cut sum plus the number of vertices `v` with `f v ≠ f (σ v)`. -/
theorem cut_sum_eq_free_add_matched {S : Finset (V × V)} {X : V → V → ℝ}
    (hsym : ∀ u v, X u v = X v u)
    (hrow : ∀ u, ∑ v, X u v = 1)
    (hnn : ∀ u v, 0 ≤ X u v)
    (hone : ∀ e ∈ S, X e.1 e.2 = 1)
    (f : V → Bool) {σ : V → V}
    (hfix : ∀ u ∈ free S univ, σ u = u)
    (hcov : ∀ u ∈ covered S, (u, σ u) ∈ S ∨ (σ u, u) ∈ S) :
    (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) =
      (∑ u ∈ free S univ, ∑ v ∈ (free S univ).filter (fun v => f u ≠ f v), X u v) +
        ((univ.filter (fun v => f v ≠ f (σ v))).card : ℝ) := by
  have hdisj : Disjoint (free S univ) (covered S) := disjoint_sdiff_self_left
  have hunion : free S univ ∪ covered S = univ := by
    rw [free, sdiff_union_of_subset (subset_univ (covered S))]
  have hsplit :
      (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) =
        (∑ u ∈ free S univ, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) +
          (∑ u ∈ covered S, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) := by
    rw [← sum_union hdisj, hunion]
  rw [hsplit]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    symm
    refine sum_subset (filter_subset_filter _ (subset_univ (free S univ))) ?_
    intro v hv hvn
    have hfv : f u ≠ f v := (mem_filter.mp hv).2
    have hv_cov : v ∈ covered S := by
      by_contra hnot
      exact hvn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hnot⟩, hfv⟩)
    exact entry_eq_zero_of_free_covered hsym hrow hnn hone hu hv_cov
  · have hcov_sum :
        ∀ u ∈ covered S,
          (∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) =
            if f u ≠ f (σ u) then (1 : ℝ) else 0 := by
      intro u hu
      have hmate := hcov u hu
      by_cases hne : f u ≠ f (σ u)
      · rw [if_pos hne]
        rw [sum_eq_single (σ u)]
        · exact entry_eq_one hsym hone hmate
        · intro v _ hvs
          exact entry_eq_zero_of_ne_mate hsym hrow hnn hone hmate hvs
        · intro hnot
          exact absurd (mem_filter.mpr ⟨mem_univ (σ u), hne⟩) hnot
      · rw [if_neg hne]
        refine sum_eq_zero fun v hv => ?_
        have hfv : f u ≠ f v := (mem_filter.mp hv).2
        have hvs : v ≠ σ u := fun heq => hne (heq ▸ hfv)
        exact entry_eq_zero_of_ne_mate hsym hrow hnn hone hmate hvs
    rw [sum_congr rfl hcov_sum]
    have hfilter_eq :
        (covered S).filter (fun v => f v ≠ f (σ v)) =
          univ.filter (fun v => f v ≠ f (σ v)) := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact And.right
      · intro hne
        refine ⟨?_, hne⟩
        by_contra hnot
        have hv_free : v ∈ free S univ := mem_sdiff.mpr ⟨mem_univ v, hnot⟩
        exact hne (by rw [hfix v hv_free])
    rw [← sum_filter, hfilter_eq, sum_const, nsmul_eq_mul, mul_one]

#print axioms exists_mate_involution
#print axioms free_row_sum
#print axioms cut_sum_eq_free_add_matched

end TerminalChains
