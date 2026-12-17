import TerminalChains

/-!
Color splits and the directed cut identity for `TerminalChains`.
Each color class and its complement give two `τ`-closed subsets with no fixed points.
For a symmetric function `X`, the directed cut sum is equal to two times the sum between the two classes.
For each color `f : V → Bool`, one value `b` gives a class with count less than or equal to its complement.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_le_clean_add_six
    {τ : V → V} {f : V → Bool}
    (htips : (tips τ univ).card = 3)
    (hmis : (univ.filter (fun v => f v ≠ f (τ v))).card < 4)
    (S : Finset V) :
    S.card ≤ (S.filter (fun v => τ v ≠ v ∧ f v = f (τ v))).card + 6 := by
  set S' : Finset V := S.filter (fun v => τ v ≠ v ∧ f v = f (τ v))
  set M : Finset V := univ.filter (fun v => f v ≠ f (τ v))
  have hsub : S \ S' ⊆ tips τ univ ∪ M := by
    intro v hv
    have hvS : v ∈ S := (mem_sdiff.mp hv).1
    have hvnot : ¬ (τ v ≠ v ∧ f v = f (τ v)) := fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvS, h⟩)
    by_cases hfix : τ v = v
    · exact mem_union_left M (mem_filter.mpr ⟨mem_univ v, hfix⟩)
    · have hne : f v ≠ f (τ v) := fun heq => hvnot ⟨hfix, heq⟩
      exact mem_union_right (tips τ univ) (mem_filter.mpr ⟨mem_univ v, hne⟩)
  have hdiff_le : (S \ S').card ≤ (tips τ univ).card + M.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hsum : (S \ S').card + S'.card = S.card :=
    card_sdiff_add_card_eq_card (filter_subset _ S)
  omega

/-- Remove fixed points and vertices with `f v ≠ f (τ v)` from a color class `A` and its complement `Aᶜ`.
The two subsets `U` and `B` are invariant for `τ` and have no fixed points.
Their counts obey `Fintype.card V ≤ 3 * B.card`, `0 < B.card`, and `96 * d + 16 ≤ U.card`. -/
theorem exists_closed_split
    {τ : V → V} {f : V → Bool} {b : Bool} {d : ℕ}
    (hτ : Function.Involutive τ)
    (htips : (tips τ univ).card = 3)
    (hbal : (univ.filter (fun v => f v = b)).card ≤ (univ.filter (fun v => f v = b))ᶜ.card)
    (hA : 96 * d + 22 ≤ (univ.filter (fun v => f v = b)).card)
    (hmis : (univ.filter (fun v => f v ≠ f (τ v))).card < 4) :
    ∃ U B : Finset V,
      U ⊆ univ.filter (fun v => f v = b) ∧
      B ⊆ (univ.filter (fun v => f v = b))ᶜ ∧
      (∀ u ∈ U, τ u ∈ U) ∧
      (∀ u ∈ B, τ u ∈ B) ∧
      (∀ u ∈ U, τ u ≠ u) ∧
      (∀ u ∈ B, τ u ≠ u) ∧
      Fintype.card V ≤ 3 * B.card ∧
      0 < B.card ∧
      96 * d + 16 ≤ U.card := by
  set A : Finset V := univ.filter (fun v => f v = b)
  set U : Finset V := A.filter (fun v => τ v ≠ v ∧ f v = f (τ v))
  set B : Finset V := Aᶜ.filter (fun v => τ v ≠ v ∧ f v = f (τ v))
  have hU_card : A.card ≤ U.card + 6 := card_le_clean_add_six htips hmis A
  have hB_card : Aᶜ.card ≤ B.card + 6 := card_le_clean_add_six htips hmis Aᶜ
  have hV : A.card + Aᶜ.card = Fintype.card V := by
    have hcompl : Aᶜ.card = Fintype.card V - A.card := card_compl A
    have hle : A.card ≤ Fintype.card V := card_le_univ A
    omega
  refine ⟨U, B, filter_subset _ A, filter_subset _ Aᶜ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨huA, hne, heq⟩ := mem_filter.mp hu
    have hfu : f u = b := (mem_filter.mp huA).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ (τ u), ?_⟩, ?_, ?_⟩
    · rw [← heq, hfu]
    · intro hfix
      exact hne (by simpa [hτ u] using hfix.symm)
    · rw [hτ u, heq]
  · intro u hu
    obtain ⟨huAc, hne, heq⟩ := mem_filter.mp hu
    have hfu : f u ≠ b := by
      intro hfb
      exact (mem_compl.mp huAc) (mem_filter.mpr ⟨mem_univ u, hfb⟩)
    refine mem_filter.mpr ⟨mem_compl.mpr ?_, ?_, ?_⟩
    · intro hmem
      exact hfu (heq.trans (mem_filter.mp hmem).2)
    · intro hfix
      exact hne (by simpa [hτ u] using hfix.symm)
    · rw [hτ u, heq]
  · intro u hu
    exact (mem_filter.mp hu).2.1
  · intro u hu
    exact (mem_filter.mp hu).2.1
  · omega
  · omega
  · omega

/-- For a symmetric function `X`, the directed cut sum is equal to two times the sum from `A` to `Aᶜ`. -/
theorem directed_cut_eq_two_mul
    {X : V → V → ℝ} (hsym : ∀ u v, X u v = X v u) (f : V → Bool) (b : Bool) :
    (∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v) =
      2 * ∑ u ∈ univ.filter (fun v => f v = b),
        ∑ v ∈ (univ.filter (fun v => f v = b))ᶜ, X u v := by
  set A : Finset V := univ.filter (fun v => f v = b)
  rw [← Finset.sum_add_sum_compl A (fun u => ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v)]
  have h1 :
      ∑ u ∈ A, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v =
        ∑ u ∈ A, ∑ v ∈ Aᶜ, X u v := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
    have hfu : f u = b := (mem_filter.mp hu).2
    ext v
    simp [A, hfu, ne_comm]
  have h2 :
      ∑ u ∈ Aᶜ, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v =
        ∑ u ∈ A, ∑ v ∈ Aᶜ, X u v := by
    have hinner :
        ∑ u ∈ Aᶜ, ∑ v ∈ univ.filter (fun v => f u ≠ f v), X u v =
          ∑ u ∈ Aᶜ, ∑ v ∈ A, X u v := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
      have hfu : f u ≠ b := by
        intro hfb
        exact (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, hfb⟩)
      ext v
      simp only [mem_filter, mem_univ, true_and, A]
      cases h1u : f u <;> cases h1v : f v <;> cases b <;> simp_all
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact hsym v u
  rw [h1, h2, two_mul]

/-- Each color `f : V → Bool` has a value `b` with class count less than or equal to the complement count. -/
theorem exists_color_card_le_compl (f : V → Bool) :
    ∃ b : Bool,
      (univ.filter (fun v => f v = b)).card ≤ (univ.filter (fun v => f v = b))ᶜ.card := by
  set T : Finset V := univ.filter (fun v => f v = true)
  set F : Finset V := univ.filter (fun v => f v = false)
  have hTc : Tᶜ = F := by
    ext v
    simp [T, F]
  have hFc : Fᶜ = T := by
    ext v
    simp [T, F]
  rcases le_total T.card F.card with h | h
  · exact ⟨true, by simpa [hTc] using h⟩
  · exact ⟨false, by simpa [hFc] using h⟩

#print axioms exists_closed_split
#print axioms directed_cut_eq_two_mul
#print axioms exists_color_card_le_compl

end TerminalChains
