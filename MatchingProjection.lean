import MatchingLabels

/-!
# Edge copies in a matching law

Each edge in `A` has two copies in `E ⊕ ↥A`.
Each other edge has one copy in `E ⊕ ↥A`.
No matching uses two copies of an edge.
Thus, each matching on `E ⊕ ↥A` gives a matching on `E`.
Each edge in `A` occurs in `2 / k` of these matchings, and each other edge occurs in `1 / k`.
-/

namespace CyclePorts

open Finset

theorem project_labels {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {k : ℕ} (d : E → V × V) (hk : 0 < k) (hloop : ∀ e, (d e).1 ≠ (d e).2) (A : Finset E)
    (hr : ∀ F : V → ℕ, (∑ e, (F ((Sum.elim d (fun e : ↥A => d e.val)) e).1 +
      F ((Sum.elim d (fun e : ↥A => d e.val)) e).2)) = k * ∑ u, F u)
    (hpt : OddMatching.Point (RailBridge.graphPoint k (Sum.elim d (fun e : ↥A => d e.val)))) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (M : J → Finset E),
      (∀ j u, ∃! e, e ∈ M j ∧ ((d e).1 = u ∨ (d e).2 = u)) ∧
      ∀ e, k * (Finset.univ.filter fun j => e ∈ M j).card =
        (if e ∈ A then 2 else 1) * Fintype.card J := by
  let d' : E ⊕ ↥A → V × V := Sum.elim d (fun e : ↥A => d e.val)
  let p : E ⊕ ↥A → E := Sum.elim id Subtype.val
  have hdp : ∀ x, d (p x) = d' x := by
    intro x
    cases x <;> rfl
  have hloop' : ∀ x, (d' x).1 ≠ (d' x).2 := by
    intro x
    rw [← hdp x]
    exact hloop (p x)
  obtain ⟨J, _, _, F, hcov, hfreq⟩ := hpt.label_cover d' hk hloop' hr
  refine ⟨J, inferInstance, inferInstance, fun j => (F j).image p, ?_, ?_⟩
  · intro j u
    obtain ⟨x, ⟨hxF, hxu⟩, huniq⟩ := hcov j u
    refine ⟨p x, ⟨mem_image_of_mem p hxF, by rwa [hdp]⟩, ?_⟩
    rintro e ⟨heM, heu⟩
    obtain ⟨y, hyF, rfl⟩ := mem_image.mp heM
    have hyx : y = x := huniq y ⟨hyF, by rwa [← hdp]⟩
    exact congrArg p hyx
  · intro e
    by_cases he : e ∈ A
    · have hcard : (univ.filter fun j => e ∈ (F j).image p).card =
          (univ.filter fun j => Sum.inl e ∈ F j).card +
          (univ.filter fun j => Sum.inr ⟨e, he⟩ ∈ F j).card := by
        simp only [card_filter, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have hnot : ¬ (Sum.inl e ∈ F j ∧ Sum.inr ⟨e, he⟩ ∈ F j) := by
          rintro ⟨h1, h2⟩
          obtain ⟨x, _, huniq⟩ := hcov j (d e).1
          exact Sum.inl_ne_inr ((huniq _ ⟨h1, Or.inl rfl⟩).trans (huniq _ ⟨h2, Or.inl rfl⟩).symm)
        have hmem : e ∈ (F j).image p ↔ Sum.inl e ∈ F j ∨ Sum.inr ⟨e, he⟩ ∈ F j := by
          constructor
          · intro h
            obtain ⟨x, hxF, hpx⟩ := mem_image.mp h
            rcases x with e' | ⟨e', he'⟩
            · simp only [p, Sum.elim_inl, id_eq] at hpx
              exact Or.inl (hpx ▸ hxF)
            · simp only [p, Sum.elim_inr] at hpx
              subst hpx
              exact Or.inr hxF
          · rintro (h | h)
            · exact mem_image.mpr ⟨Sum.inl e, h, rfl⟩
            · exact mem_image.mpr ⟨Sum.inr ⟨e, he⟩, h, rfl⟩
        by_cases h1 : Sum.inl e ∈ F j <;> by_cases h2 : Sum.inr ⟨e, he⟩ ∈ F j <;> simp_all
      rw [if_pos he, hcard, mul_add, hfreq (Sum.inl e), hfreq (Sum.inr ⟨e, he⟩), two_mul]
    · have hfilt : (univ.filter fun j => e ∈ (F j).image p) =
          (univ.filter fun j => Sum.inl e ∈ F j) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨x, hxF, hpx⟩
          rcases x with e' | ⟨e', he'⟩
          · simp only [p, Sum.elim_inl, id_eq] at hpx
            exact hpx ▸ hxF
          · simp only [p, Sum.elim_inr] at hpx
            exact (he (hpx ▸ he')).elim
        · intro h
          exact ⟨Sum.inl e, h, rfl⟩
      rw [if_neg he, hfilt, hfreq (Sum.inl e), one_mul]

#print axioms project_labels

end CyclePorts
