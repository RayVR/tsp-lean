import RobustTripleCuts
import StrictNeighbors
import Mathlib.Combinatorics.Hall.Basic

/-!
# Price balance

A half-size positive-price set has at most five vertices. Strict zero-price
expansion gives a matching between the set and its complement.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- A positive-price set that contains half the vertices has at most five vertices. -/
theorem independent_price_bound (hu : TripleWeights U)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (P : Finset V) (hhalf : 2 * P.card = Fintype.card V)
    (hpos : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 0 < f i j) :
    P.card ≤ 5 := by
  classical
  by_cases hsmall : P.card ≤ 1
  · omega
  have hP : 2 ≤ Fintype.card ↑P := by
    simpa [Fintype.card_coe] using hsmall
  let A : ↑P → Finset V := fun i ↦ {i.1}
  have hmain := hu.robust_support_bound hP (fun i j ↦ (f i j : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun i j ↦ by
      simp only
      exact_mod_cast hf i j) A
    (fun i ↦ singleton_nonempty i.1)
    (fun i j hij ↦ disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hij))
    (fun i j hij a ha b hb ↦ by
      simp only [A, mem_singleton] at ha hb
      subst a
      subst b
      change (1 : ℝ) ≤ (f i.1 j.1 : ℕ)
      exact_mod_cast Nat.succ_le_iff.mpr
        (hpos i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hij)))
  simp only [A, card_singleton, Nat.cast_one, sum_const, card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_one] at hmain
  have hhalf' : (Fintype.card V : ℝ) = 2 * P.card := by
    exact_mod_cast hhalf.symm
  have hlt : (P.card : ℝ) < 6 := by
    rw [hhalf'] at hmain
    linarith
  have hlt' : P.card < 6 := by exact_mod_cast hlt
  omega

/-- The zero-price neighbors of a subset lie on the opposite shore. -/
def zeroNeighbors (f : V → V → ℕ) (P : Finset V)
    (S : Finset ↑P) : Finset ↑Pᶜ :=
  S.biUnion fun i ↦ univ.filter fun j ↦ f i.1 j.1 = 0

/-- Strict expansion gives a zero-price perfect matching to the complement. -/
theorem zero_matching_of_strict_neighbors
    (f : V → V → ℕ) (P : Finset V)
    (hhalf : 2 * P.card = Fintype.card V) (hP : 2 ≤ P.card)
    (hexpand : ∀ S : Finset ↑P, S.Nonempty → S ≠ univ →
      S.card < (zeroNeighbors f P S).card) :
    ∃ e : ↑P ≃ ↑Pᶜ, ∀ i, f i.1 (e i).1 = 0 := by
  classical
  let N : ↑P → Finset ↑Pᶜ :=
    fun i ↦ univ.filter fun j ↦ f i.1 j.1 = 0
  have hcard : Fintype.card ↑P = Fintype.card ↑Pᶜ := by
    simp only [Fintype.card_coe, card_compl]
    omega
  have hall (S : Finset ↑P) : S.card ≤ (S.biUnion N).card := by
    by_cases hS0 : S = ∅
    · simp [hS0]
    by_cases hSuniv : S = univ
    · subst S
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < P.card)
      let iP : ↑P := ⟨i, hi⟩
      let T : Finset ↑P := univ.erase iP
      have hTcard : T.card = P.card - 1 := by
        simp [T, Fintype.card_coe]
      have hTne : T.Nonempty := by
        exact card_pos.mp (by rw [hTcard]; omega)
      have hTproper : T ≠ univ := by
        intro heq
        have : iP ∉ T := not_mem_erase iP univ
        exact this (heq ▸ mem_univ iP)
      have hstrict := hexpand T hTne hTproper
      change T.card < (T.biUnion N).card at hstrict
      have hsub : T.biUnion N ⊆ univ.biUnion N := by
        intro b hb
        obtain ⟨j, hjT, hjb⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨j, mem_univ j, hjb⟩
      have hle := card_le_card hsub
      have hupper : (univ.biUnion N).card ≤ Fintype.card ↑Pᶜ :=
        card_le_univ _
      have hcompcard : Pᶜ.card = P.card := by
        rw [card_compl]
        omega
      rw [card_univ, Fintype.card_coe]
      rw [Fintype.card_coe, hcompcard] at hupper
      omega
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hS0
      simpa [zeroNeighbors, N] using (Nat.le_of_lt (hexpand S hne hSuniv))
  obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcard⟩
  refine ⟨Equiv.ofBijective g hbij, fun i ↦ ?_⟩
  exact (mem_filter.mp (hmem i)).2

/-- After contraction, each nonempty proper shore has a zero-price arc to its complement. -/
theorem contracted_zero_arc
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (P : Finset V)
    (hexpand : ∀ S : Finset ↑P, S.Nonempty → S ≠ univ →
      S.card < (zeroNeighbors f P S).card)
    (e : ↑P ≃ ↑Pᶜ) (S : Finset ↑P)
    (hS : S.Nonempty) (hSproper : S ≠ univ) :
    ∃ i ∈ S, ∃ j ∉ S, f (e i).1 j.1 = 0 := by
  classical
  let T : Finset ↑P := Sᶜ
  have hTne : T.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra h
      push_neg at h
      exact hSproper (eq_univ_of_forall h)
    exact ⟨i, mem_compl.mpr hi⟩
  have hTproper : T ≠ univ := by
    obtain ⟨i, hi⟩ := hS
    intro hTuniv
    have hiT : i ∈ T := hTuniv ▸ mem_univ i
    exact (mem_compl.mp hiT) hi
  have hstrict := hexpand T hTne hTproper
  by_contra! harc
  have hsub : zeroNeighbors f P T ⊆ T.image e := by
    intro b hb
    obtain ⟨j, hjT, hjb⟩ := mem_biUnion.mp hb
    have hjzero : f j.1 b.1 = 0 := (mem_filter.mp hjb).2
    let i : ↑P := e.symm b
    have hiT : i ∈ T := by
      apply mem_compl.mpr
      intro hiS
      have hne : j ∉ S := mem_compl.mp hjT
      have := harc i hiS j hne
      rw [hf, Equiv.apply_symm_apply] at this
      exact this hjzero
    exact mem_image.mpr ⟨i, hiT, e.apply_symm_apply b⟩
  have hcardle := card_le_card hsub
  rw [card_image_of_injective _ e.injective] at hcardle
  omega

/-- A half-size independent set has a zero-price matching with connected contraction. -/
theorem price_balance (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (f : V → V → ℕ) (hf : ∀ i j, f i j = f j i)
    (hcost : objective (fun i j ↦ (f i j : ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x →
      1 < objective (fun i j ↦ (f i j : ℝ)) x)
    (P : Finset V) (hhalf : 2 * P.card = Fintype.card V)
    (hpos : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 0 < f i j) :
    2 ≤ P.card ∧ P.card ≤ 5 ∧
      ∃ e : ↑P ≃ ↑Pᶜ,
        (∀ i, f i.1 (e i).1 = 0) ∧
        ∀ S : Finset ↑P, S.Nonempty → S ≠ univ →
          ∃ i ∈ S, ∃ j ∉ S, f (e i).1 j.1 = 0 := by
  classical
  have hP : 2 ≤ P.card := by omega
  have hP5 := independent_price_bound hu f hf hcost P hhalf hpos
  have hexpand : ∀ S : Finset ↑P, S.Nonempty → S ≠ univ →
      S.card < (zeroNeighbors f P S).card := by
    intro S hS hSproper
    let I : Finset V := S.image Subtype.val
    let N : Finset V := (zeroNeighbors f P S).image Subtype.val
    have hIcard : I.card = S.card := by
      exact card_image_of_injective S Subtype.val_injective
    have hNcard : N.card = (zeroNeighbors f P S).card := by
      exact card_image_of_injective _ Subtype.val_injective
    have hdisj : Disjoint I N := by
      rw [Finset.disjoint_left]
      intro i hiI hiN
      obtain ⟨a, haS, rfl⟩ := mem_image.mp hiI
      obtain ⟨b, _, hab⟩ := mem_image.mp hiN
      have haP : a.1 ∈ P := a.2
      have hbcomp : b.1 ∈ Pᶜ := b.2
      rw [hab] at hbcomp
      exact (mem_compl.mp hbcomp) haP
    have hIne : I.Nonempty := by
      obtain ⟨i, hi⟩ := hS
      exact ⟨i.1, mem_image.mpr ⟨i, hi, rfl⟩⟩
    have hzero : ∀ i ∈ I, ∀ j, i ≠ j → f i j = 0 → j ∈ N := by
      intro i hiI j hij hfj
      obtain ⟨a, haS, rfl⟩ := mem_image.mp hiI
      have hjP : j ∉ P := by
        intro hjP
        exact (Nat.ne_of_gt (hpos a.1 a.2 j hjP hij)) hfj
      let b : ↑Pᶜ := ⟨j, mem_compl.mpr hjP⟩
      apply mem_image.mpr
      refine ⟨b, ?_, rfl⟩
      apply mem_biUnion.mpr
      refine ⟨a, haS, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact hfj
    have hproper : I ∪ N ≠ univ := by
      intro huniv
      obtain ⟨a, haS⟩ : ∃ a : ↑P, a ∉ S := by
        by_contra h
        push_neg at h
        apply hSproper
        apply eq_univ_of_forall
        intro a
        exact h a
      have haunion : a.1 ∈ I ∪ N := huniv ▸ mem_univ a.1
      rcases mem_union.mp haunion with haI | haN
      · obtain ⟨b, hbS, hba⟩ := mem_image.mp haI
        have hba' : b = a := Subtype.ext hba
        exact haS (hba' ▸ hbS)
      · obtain ⟨b, _, hba⟩ := mem_image.mp haN
        have hbcomp := b.2
        rw [hba] at hbcomp
        exact (mem_compl.mp hbcomp) a.2
    have hbound := TripleWeights.strict_neighbors hu (by omega) f hf hcost hlow
      I N hdisj hIne hzero
    rw [hIcard, hNcard] at hbound
    exact hbound.2 hproper
  obtain ⟨e, he⟩ := zero_matching_of_strict_neighbors f P hhalf hP hexpand
  refine ⟨hP, hP5, e, he, ?_⟩
  intro S hS hSproper
  exact contracted_zero_arc f hf P hexpand e S hS hSproper

#print axioms independent_price_bound
#print axioms zero_matching_of_strict_neighbors
#print axioms contracted_zero_arc
#print axioms price_balance

end

end HalfCuts
