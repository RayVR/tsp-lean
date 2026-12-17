import OddConditioning
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Each invariant matching polynomial reduces to a polynomial in the edges of a fixed subset.
The reduction keeps its degree and its pairings with all tests of the same degree.
A distribution on internal matchings then proves positivity.
-/

namespace MatchingInvariant

open Finset OddConditioning
noncomputable section
variable {I : Type*} [DecidableEq I]

private lemma covered_union (S T : Finset (I × I)) :
    covered (S ∪ T) = covered S ∪ covered T := by
  simp only [covered, image_union, union_assoc]
  ac_rfl

/-- Action of a vertex permutation on finite sets of ordered pairs. -/
def mapPairs (σ : Equiv.Perm I) (S : Finset (I × I)) : Finset (I × I) :=
  S.image (fun p => (σ p.1, σ p.2))

private lemma mapPairs_one (S : Finset (I × I)) : mapPairs (1 : Equiv.Perm I) S = S := by
  ext ⟨a, b⟩
  simp [mapPairs]

private lemma mapPairs_mul (σ τ : Equiv.Perm I) (S : Finset (I × I)) :
    mapPairs (σ * τ) S = mapPairs σ (mapPairs τ S) := by
  ext ⟨a, b⟩
  simp only [mapPairs, mem_image, Prod.exists, Prod.mk.injEq, Equiv.Perm.coe_mul,
    Function.comp_apply]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨τ x, τ y, ⟨x, y, hxy, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨x, y, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨u, v, huv, rfl, rfl⟩

private lemma mapPairs_insert (σ : Equiv.Perm I) (u v : I) (S : Finset (I × I)) :
    mapPairs σ (insert (u, v) S) = insert (σ u, σ v) (mapPairs σ S) := by
  simp [mapPairs]

private lemma mapPairs_union (σ : Equiv.Perm I) (S T : Finset (I × I)) :
    mapPairs σ (S ∪ T) = mapPairs σ S ∪ mapPairs σ T := by
  simp [mapPairs, image_union]

private lemma covered_mapPairs (σ : Equiv.Perm I) (S : Finset (I × I)) :
    covered (mapPairs σ S) = (covered S).image σ := by
  ext x
  simp only [covered, mapPairs, mem_union, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (⟨a, b, ⟨u, v, huv, rfl, rfl⟩, rfl⟩ | ⟨a, b, ⟨u, v, huv, rfl, rfl⟩, rfl⟩)
    · exact ⟨u, Or.inl ⟨u, v, huv, rfl⟩, rfl⟩
    · exact ⟨v, Or.inr ⟨u, v, huv, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩, rfl⟩
    · exact Or.inl ⟨σ u, σ v, ⟨u, v, huv, rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨σ u, σ v, ⟨u, v, huv, rfl, rfl⟩, rfl⟩

private lemma isMatching_mapPairs (σ : Equiv.Perm I) (S : Finset (I × I)) :
    IsMatching (mapPairs σ S) ↔ IsMatching S := by
  constructor
  · intro h
    have h' : IsMatching (mapPairs σ⁻¹ (mapPairs σ S)) := matching_perm σ⁻¹ (mapPairs σ S) h
    rwa [← mapPairs_mul, inv_mul_cancel, mapPairs_one] at h'
  · exact matching_perm σ S

private theorem tightMoment_mapPairs (k : ℕ) (σ : Equiv.Perm I) (S : Finset (I × I)) :
    tightMoment k (mapPairs σ S) = tightMoment k S :=
  tightMoment_perm k σ S

/-- Condition for permutations that keep each vertex of `A` fixed. -/
def FixesSet (A : Finset I) (σ : Equiv.Perm I) : Prop :=
  ∀ a ∈ A, σ a = a

private lemma mapPairs_eq_self_of_fixes {A : Finset I} {σ : Equiv.Perm I}
    (hσ : FixesSet A σ) {S : Finset (I × I)} (hcov : covered S ⊆ A) :
    mapPairs σ S = S := by
  ext ⟨a, b⟩
  simp only [mapPairs, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    have hx : x ∈ A := hcov (mem_covered.mpr ⟨y, Or.inl hxy⟩)
    have hy : y ∈ A := hcov (mem_covered.mpr ⟨x, Or.inr hxy⟩)
    rwa [hσ x hx, hσ y hy]
  · intro hab
    have ha : a ∈ A := hcov (mem_covered.mpr ⟨b, Or.inl hab⟩)
    have hb : b ∈ A := hcov (mem_covered.mpr ⟨a, Or.inr hab⟩)
    exact ⟨a, b, hab, hσ a ha, hσ b hb⟩

/-- Finite set of permutations that keep each vertex of `A` fixed. -/
def stabFinset [Fintype I] (A : Finset I) : Finset (Equiv.Perm I) :=
  univ.filter (fun σ => ∀ a ∈ A, σ a = a)

private lemma mem_stabFinset [Fintype I] {A : Finset I} {σ : Equiv.Perm I} :
    σ ∈ stabFinset A ↔ FixesSet A σ := by
  simp [stabFinset, FixesSet]

private lemma one_mem_stabFinset [Fintype I] (A : Finset I) :
    (1 : Equiv.Perm I) ∈ stabFinset A := by
  simp [stabFinset]

private lemma stabFinset_card_pos [Fintype I] (A : Finset I) :
    0 < (stabFinset A).card :=
  card_pos.mpr ⟨1, one_mem_stabFinset A⟩

private lemma mul_mem_stabFinset [Fintype I] {A : Finset I} {σ τ : Equiv.Perm I}
    (hσ : σ ∈ stabFinset A) (hτ : τ ∈ stabFinset A) :
    σ * τ ∈ stabFinset A := by
  rw [mem_stabFinset] at hσ hτ ⊢
  intro a ha
  simp [hτ a ha, hσ a ha]

private lemma inv_mem_stabFinset [Fintype I] {A : Finset I} {σ : Equiv.Perm I}
    (hσ : σ ∈ stabFinset A) :
    σ⁻¹ ∈ stabFinset A := by
  rw [mem_stabFinset] at hσ ⊢
  intro a ha
  exact σ.injective (by simp [hσ a ha])

private lemma swap_mem_stabFinset [Fintype I] {B : Finset I} {u v : I}
    (hu : u ∉ B) (hv : v ∉ B) :
    Equiv.swap u v ∈ stabFinset B := by
  rw [mem_stabFinset]
  intro a ha
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hu (h ▸ ha)) (fun h => hv (h ▸ ha))

private lemma stabFinset_sum_mul_right [Fintype I] {A : Finset I} {τ : Equiv.Perm I}
    (hτ : τ ∈ stabFinset A) (f : Equiv.Perm I → ℝ) :
    ∑ σ ∈ stabFinset A, f (σ * τ) = ∑ σ ∈ stabFinset A, f σ := by
  refine Finset.sum_bij (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact mul_mem_stabFinset hσ hτ
  · intro σ₁ _ σ₂ _ h
    exact mul_right_cancel h
  · intro σ hσ
    exact ⟨σ * τ⁻¹, mul_mem_stabFinset hσ (inv_mem_stabFinset hτ), by simp⟩
  · intro _ _
    rfl

private lemma stab_orbit_sum [Fintype I] {B : Finset I} {w : I} (hw : w ∉ B) (f : I → ℝ) :
    ((Bᶜ).card : ℝ) * (∑ τ ∈ stabFinset B, f (τ w)) =
      ((stabFinset B).card : ℝ) * (∑ v ∈ Bᶜ, f v) := by
  have hshift : ∀ v ∈ Bᶜ, ∑ τ ∈ stabFinset B, f (τ w) = ∑ τ ∈ stabFinset B, f (τ v) := by
    intro v hv
    have hvB : v ∉ B := mem_compl.mp hv
    have hsw : Equiv.swap w v ∈ stabFinset B := swap_mem_stabFinset hw hvB
    have h := stabFinset_sum_mul_right hsw (fun τ => f (τ w))
    symm
    calc
      ∑ τ ∈ stabFinset B, f (τ v)
          = ∑ τ ∈ stabFinset B, f ((τ * Equiv.swap w v) w) := by
            refine sum_congr rfl fun τ _ => ?_
            simp
      _ = ∑ τ ∈ stabFinset B, f (τ w) := h
  have hinner : ∀ τ ∈ stabFinset B, ∑ v ∈ Bᶜ, f (τ v) = ∑ v ∈ Bᶜ, f v := by
    intro τ hτ
    rw [mem_stabFinset] at hτ
    refine Finset.sum_bij (fun v _ => τ v) ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_compl] at hv ⊢
      intro hmem
      have hfix := hτ (τ v) hmem
      exact hv (τ.injective hfix ▸ hmem)
    · intro v₁ _ v₂ _ h
      exact τ.injective h
    · intro v hv
      rw [mem_compl] at hv
      refine ⟨τ⁻¹ v, ?_, by simp⟩
      rw [mem_compl]
      intro hmem
      have hfix := hτ (τ⁻¹ v) hmem
      simp only [Equiv.Perm.apply_inv_self] at hfix
      exact hv (hfix ▸ hmem)
    · intro _ _
      rfl
  calc
    ((Bᶜ).card : ℝ) * (∑ τ ∈ stabFinset B, f (τ w))
        = ∑ _v ∈ Bᶜ, ∑ τ ∈ stabFinset B, f (τ w) := by simp
    _ = ∑ v ∈ Bᶜ, ∑ τ ∈ stabFinset B, f (τ v) := sum_congr rfl hshift
    _ = ∑ τ ∈ stabFinset B, ∑ v ∈ Bᶜ, f (τ v) := sum_comm
    _ = ∑ τ ∈ stabFinset B, ∑ v ∈ Bᶜ, f v := sum_congr rfl hinner
    _ = ((stabFinset B).card : ℝ) * (∑ v ∈ Bᶜ, f v) := by simp

variable [Fintype I]

/-- All edge sets with size at most `d` and all endpoints in `A`. -/
def internalDeg (A : Finset I) (d : ℕ) : Finset (Finset (I × I)) :=
  univ.filter (fun R => R.card ≤ d ∧ covered R ⊆ A)

omit [Fintype I] in
private lemma matching_decompose_vertex {k : ℕ} {S : Finset (I × I)} (hS : IsMatching S)
    {w : I} (hw : w ∈ covered S) :
    ∃ u : I,
      u ≠ w ∧
      let S' := (S.erase (u, w)).erase (w, u)
      IsMatching S' ∧
      u ∉ covered S' ∧
      w ∉ covered S' ∧
      covered S = insert u (insert w (covered S')) ∧
      S'.card + 1 ≤ S.card ∧
      ∀ U : Finset (I × I), tightMoment k (S ∪ U) = tightMoment k (insert (u, w) S' ∪ U) := by
  obtain ⟨u, hu | hu⟩ := mem_covered.mp hw
  · have huw : u ≠ w := Ne.symm (hS.1 (w, u) hu)
    let S' := (S.erase (u, w)).erase (w, u)
    have hS'sub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hMS' : IsMatching S' := isMatching_subset hS'sub hS
    have hnot_uw : (u, w) ∉ S' := by simp [S', huw]
    have hnot_wu : (w, u) ∉ S' := by simp [S']
    have hu_free : u ∉ covered S' := by
      intro hmem
      obtain ⟨z, hz | hz⟩ := mem_covered.mp hmem
      · have hsame := hS.2 (w, u) hu (u, z) (hS'sub hz) (Or.inr (Or.inr (Or.inl rfl)))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact huw h.1.symm
        · exact hnot_uw (h.1 ▸ hz)
      · have hsame := hS.2 (w, u) hu (z, u) (hS'sub hz) (Or.inr (Or.inr (Or.inr rfl)))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact hnot_wu (h.1 ▸ hz)
        · exact huw h.1.symm
    have hw_free : w ∉ covered S' := by
      intro hmem
      obtain ⟨z, hz | hz⟩ := mem_covered.mp hmem
      · have hsame := hS.2 (w, u) hu (w, z) (hS'sub hz) (Or.inl rfl)
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact hnot_wu (h.2 ▸ hz)
        · exact huw h.2
      · have hsame := hS.2 (w, u) hu (z, w) (hS'sub hz) (Or.inr (Or.inl rfl))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact huw h.2
        · exact hnot_uw (h.2 ▸ hz)
    have hcov_eq : covered S = insert u (insert w (covered S')) := by
      ext x
      simp only [mem_covered, mem_insert]
      constructor
      · rintro ⟨z, hz | hz⟩
        · by_cases h1 : (x, z) = (w, u)
          · simp only [Prod.mk.injEq] at h1
            exact Or.inr (Or.inl h1.1)
          · by_cases h2 : (x, z) = (u, w)
            · simp only [Prod.mk.injEq] at h2
              exact Or.inl h2.1
            · exact Or.inr (Or.inr ⟨z, Or.inl (by simp [S', h1, h2, hz])⟩)
        · by_cases h1 : (z, x) = (w, u)
          · simp only [Prod.mk.injEq] at h1
            exact Or.inl h1.2
          · by_cases h2 : (z, x) = (u, w)
            · simp only [Prod.mk.injEq] at h2
              exact Or.inr (Or.inl h2.2)
            · exact Or.inr (Or.inr ⟨z, Or.inr (by simp [S', h1, h2, hz])⟩)
      · rintro (rfl | rfl | ⟨z, hz | hz⟩)
        · exact ⟨w, Or.inr hu⟩
        · exact ⟨u, Or.inl hu⟩
        · exact ⟨z, Or.inl (hS'sub hz)⟩
        · exact ⟨z, Or.inr (hS'sub hz)⟩
    have hcard_lt : S'.card + 1 ≤ S.card := by
      have hwu_in : (w, u) ∈ S.erase (u, w) := mem_erase.mpr ⟨by simp [huw.symm], hu⟩
      have h1 : S'.card + 1 = (S.erase (u, w)).card := card_erase_add_one hwu_in
      have h2 : (S.erase (u, w)).card ≤ S.card := card_erase_le
      omega
    have hmom : ∀ U : Finset (I × I), tightMoment k (S ∪ U) = tightMoment k (insert (u, w) S' ∪ U) := by
      intro U
      by_cases huwS : (u, w) ∈ S
      · have hSeq : S = insert (w, u) (insert (u, w) S') := by
          ext p
          simp only [S', mem_insert, mem_erase]
          constructor
          · intro hp
            by_cases h1 : p = (w, u)
            · exact Or.inl h1
            · by_cases h2 : p = (u, w)
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨h1, h2, hp⟩)
          · rintro (rfl | rfl | ⟨_, _, hp⟩)
            · exact hu
            · exact huwS
            · exact hp
        rw [hSeq, insert_union, insert_union, tightMoment_swap, insert_idem, ← insert_union]
      · have hSeq : S = insert (w, u) S' := by
          ext p
          simp only [S', mem_insert, mem_erase]
          constructor
          · intro hp
            by_cases h1 : p = (w, u)
            · exact Or.inl h1
            · refine Or.inr ⟨h1, fun h2 => huwS (h2 ▸ hp), hp⟩
          · rintro (rfl | ⟨_, _, hp⟩)
            · exact hu
            · exact hp
        rw [hSeq, insert_union, tightMoment_swap, ← insert_union]
    exact ⟨u, huw, hMS', hu_free, hw_free, hcov_eq, hcard_lt, hmom⟩
  · have huw : u ≠ w := hS.1 (u, w) hu
    let S' := (S.erase (u, w)).erase (w, u)
    have hS'sub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hMS' : IsMatching S' := isMatching_subset hS'sub hS
    have hnot_uw : (u, w) ∉ S' := by simp [S', huw]
    have hnot_wu : (w, u) ∉ S' := by simp [S']
    have hu_free : u ∉ covered S' := by
      intro hmem
      obtain ⟨z, hz | hz⟩ := mem_covered.mp hmem
      · have hsame := hS.2 (u, w) hu (u, z) (hS'sub hz) (Or.inl rfl)
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact hnot_uw (h.2 ▸ hz)
        · exact huw h.2.symm
      · have hsame := hS.2 (u, w) hu (z, u) (hS'sub hz) (Or.inr (Or.inl rfl))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact huw h.2.symm
        · exact hnot_wu (h.2 ▸ hz)
    have hw_free : w ∉ covered S' := by
      intro hmem
      obtain ⟨z, hz | hz⟩ := mem_covered.mp hmem
      · have hsame := hS.2 (u, w) hu (w, z) (hS'sub hz) (Or.inr (Or.inr (Or.inl rfl)))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact huw h.1
        · exact hnot_wu (h.1 ▸ hz)
      · have hsame := hS.2 (u, w) hu (z, w) (hS'sub hz) (Or.inr (Or.inr (Or.inr rfl)))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact hnot_uw (h.1 ▸ hz)
        · exact huw h.1
    have hcov_eq : covered S = insert u (insert w (covered S')) := by
      ext x
      simp only [mem_covered, mem_insert]
      constructor
      · rintro ⟨z, hz | hz⟩
        · by_cases h1 : (x, z) = (w, u)
          · simp only [Prod.mk.injEq] at h1
            exact Or.inr (Or.inl h1.1)
          · by_cases h2 : (x, z) = (u, w)
            · simp only [Prod.mk.injEq] at h2
              exact Or.inl h2.1
            · exact Or.inr (Or.inr ⟨z, Or.inl (by simp [S', h1, h2, hz])⟩)
        · by_cases h1 : (z, x) = (w, u)
          · simp only [Prod.mk.injEq] at h1
            exact Or.inl h1.2
          · by_cases h2 : (z, x) = (u, w)
            · simp only [Prod.mk.injEq] at h2
              exact Or.inr (Or.inl h2.2)
            · exact Or.inr (Or.inr ⟨z, Or.inr (by simp [S', h1, h2, hz])⟩)
      · rintro (rfl | rfl | ⟨z, hz | hz⟩)
        · exact ⟨w, Or.inl hu⟩
        · exact ⟨u, Or.inr hu⟩
        · exact ⟨z, Or.inl (hS'sub hz)⟩
        · exact ⟨z, Or.inr (hS'sub hz)⟩
    have hcard_lt : S'.card + 1 ≤ S.card := by
      have h1 : S'.card ≤ (S.erase (u, w)).card := card_erase_le
      have h2 : (S.erase (u, w)).card + 1 = S.card := card_erase_add_one hu
      omega
    have hmom : ∀ U : Finset (I × I), tightMoment k (S ∪ U) = tightMoment k (insert (u, w) S' ∪ U) := by
      intro U
      by_cases hwuS : (w, u) ∈ S
      · have hSeq : S = insert (w, u) (insert (u, w) S') := by
          ext p
          simp only [S', mem_insert, mem_erase]
          constructor
          · intro hp
            by_cases h1 : p = (w, u)
            · exact Or.inl h1
            · by_cases h2 : p = (u, w)
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨h1, h2, hp⟩)
          · rintro (rfl | rfl | ⟨_, _, hp⟩)
            · exact hwuS
            · exact hu
            · exact hp
        rw [hSeq, insert_union, insert_union, tightMoment_swap, insert_idem, ← insert_union]
      · have hSeq : S = insert (u, w) S' := by
          ext p
          simp only [S', mem_insert, mem_erase]
          constructor
          · intro hp
            by_cases h2 : p = (u, w)
            · exact Or.inl h2
            · refine Or.inr ⟨fun h1 => hwuS (h1 ▸ hp), h2, hp⟩
          · rintro (rfl | ⟨_, _, hp⟩)
            · exact hu
            · exact hp
        rw [hSeq]
    exact ⟨u, huw, hMS', hu_free, hw_free, hcov_eq, hcard_lt, hmom⟩

private theorem orbit_internal_reduction_matching {k d : ℕ}
    (hcard : Fintype.card I = 2 * k + 1) (hd : 2 * d ≤ k) (A : Finset I) :
    ∀ n : ℕ, ∀ S : Finset (I × I),
      IsMatching S → S.card ≤ d → (covered S \ A).card = n →
      ∃ q : Finset (I × I) → ℝ,
        ∀ T : Finset (I × I), T.card ≤ d →
          (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
            ∑ R ∈ internalDeg A d, q R * tightMoment k (R ∪ T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hMS hScard hnext
    by_cases hn : n = 0
    · have hcovA : covered S ⊆ A := by
        have hempty : covered S \ A = ∅ := card_eq_zero.mp (hnext.trans hn)
        exact sdiff_eq_empty_iff_subset.mp hempty
      have hSmem : S ∈ internalDeg A d := by
        simp [internalDeg, hScard, hcovA]
      refine ⟨fun R => if R = S then ((stabFinset A).card : ℝ) else 0, ?_⟩
      intro T _
      have hlhs :
          (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
            ((stabFinset A).card : ℝ) * tightMoment k (S ∪ T) := by
        calc
          ∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)
              = ∑ _σ ∈ stabFinset A, tightMoment k (S ∪ T) :=
                sum_congr rfl fun σ hσ => by
                  rw [mapPairs_eq_self_of_fixes (mem_stabFinset.mp hσ) hcovA]
          _ = ((stabFinset A).card : ℝ) * tightMoment k (S ∪ T) := by simp
      rw [hlhs, ← add_sum_erase (internalDeg A d) _ hSmem]
      have hrest :
          ∑ R ∈ (internalDeg A d).erase S,
            (if R = S then ((stabFinset A).card : ℝ) else 0) * tightMoment k (R ∪ T) = 0 :=
        sum_eq_zero fun R hR => by simp [(mem_erase.mp hR).1]
      rw [hrest, add_zero]
      simp
    · have hnonempty : (covered S \ A).Nonempty := card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hnonempty
      have hw_cov : w ∈ covered S := (mem_sdiff.mp hw).1
      have hw_notA : w ∉ A := (mem_sdiff.mp hw).2
      obtain ⟨u, huw, hMS', hu_free, hw_free, hcov_eq, hS'card_lt, hmom⟩ :=
        matching_decompose_vertex (k := k) hMS hw_cov
      set S' := (S.erase (u, w)).erase (w, u)
      let B : Finset I := insert u (A ∪ covered S')
      let Arem : Finset I := A \ insert u (covered S')
      have hw_notB : w ∉ B := by
        simp only [B, mem_insert, mem_union, not_or]
        exact ⟨huw.symm, hw_notA, hw_free⟩
      have hBc_pos : (0 : ℝ) < ((Bᶜ).card : ℝ) :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨w, mem_compl.mpr hw_notB⟩)
      have hBc_ne : ((Bᶜ).card : ℝ) ≠ 0 := ne_of_gt hBc_pos
      have hH_pos : (0 : ℝ) < ((stabFinset B).card : ℝ) :=
        Nat.cast_pos.mpr (stabFinset_card_pos B)
      have hH_ne : ((stabFinset B).card : ℝ) ≠ 0 := ne_of_gt hH_pos
      have hS'card : S'.card ≤ d := by omega
      have hS'ext_lt : (covered S' \ A).card < n := by
        rw [← hnext]
        refine card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨sdiff_subset_sdiff ?_ Subset.rfl, ?_⟩
        · rw [hcov_eq]
          intro x hx
          exact mem_insert_of_mem (mem_insert_of_mem hx)
        · intro heq
          have hw' : w ∈ covered S' \ A := heq ▸ hw
          exact hw_free (mem_sdiff.mp hw').1
      obtain ⟨q0, hq0⟩ := ih (covered S' \ A).card hS'ext_lt S' hMS' hS'card rfl
      have hqa_exists : ∀ a ∈ Arem,
          ∃ q : Finset (I × I) → ℝ,
            ∀ T : Finset (I × I), T.card ≤ d →
              (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ (insert (u, a) S') ∪ T)) =
                ∑ R ∈ internalDeg A d, q R * tightMoment k (R ∪ T) := by
        intro a ha
        have haA : a ∈ A := (mem_sdiff.mp ha).1
        have ha_not : a ∉ insert u (covered S') := (mem_sdiff.mp ha).2
        have hua : u ≠ a := fun h => ha_not (mem_insert.mpr (Or.inl h.symm))
        have ha_free : a ∉ covered S' := fun h => ha_not (mem_insert.mpr (Or.inr h))
        have hMa : IsMatching (insert (u, a) S') :=
          isMatching_insert_free hMS' hua hu_free ha_free
        have hcard_a : (insert (u, a) S').card ≤ d :=
          (card_insert_le (u, a) S').trans (by omega)
        have hext_lt : (covered (insert (u, a) S') \ A).card < n := by
          rw [← hnext]
          refine card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro x hx
            rw [mem_sdiff] at hx ⊢
            rw [covered_insert] at hx
            rcases mem_insert.mp hx.1 with hxu | h1
            · rw [hxu]
              exact ⟨hcov_eq ▸ mem_insert_self u _, hxu ▸ hx.2⟩
            · rcases mem_insert.mp h1 with hxa | h2
              · exact absurd (hxa.symm ▸ haA) hx.2
              · exact ⟨hcov_eq ▸ mem_insert_of_mem (mem_insert_of_mem h2), hx.2⟩
          · intro heq
            have hw' : w ∈ covered (insert (u, a) S') \ A := heq ▸ hw
            rw [mem_sdiff, covered_insert] at hw'
            rcases mem_insert.mp hw'.1 with h1 | h2
            · exact huw h1.symm
            · rcases mem_insert.mp h2 with rfl | h3
              · exact hw_notA haA
              · exact hw_free h3
        exact ih (covered (insert (u, a) S') \ A).card hext_lt (insert (u, a) S') hMa hcard_a rfl
      choose qa hqa using hqa_exists
      refine ⟨fun R => (q0 R - ∑ a ∈ Arem.attach, qa a.1 a.2 R) / ((Bᶜ).card : ℝ), ?_⟩
      intro T hT
      have hstep :
          ((Bᶜ).card : ℝ) * (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
            (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S' ∪ T)) -
              ∑ a ∈ Arem.attach,
                ∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ (insert (u, a.1) S') ∪ T) := by
        have hAsubB : A ⊆ B := fun a ha => mem_insert_of_mem (mem_union_left _ ha)
        have hHsub : ∀ τ ∈ stabFinset B, τ ∈ stabFinset A := fun τ hτ => by
          rw [mem_stabFinset] at hτ ⊢
          exact fun a ha => hτ a (hAsubB ha)
        have hdouble :
            ((stabFinset B).card : ℝ) * ((Bᶜ).card : ℝ) *
                (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
              ((stabFinset B).card : ℝ) *
                (∑ σ ∈ stabFinset A,
                  ∑ v ∈ Bᶜ, tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T)) := by
          have h1 :
              ((stabFinset B).card : ℝ) *
                  (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
                ∑ σ ∈ stabFinset A, ∑ τ ∈ stabFinset B,
                  tightMoment k (mapPairs (σ * τ) S ∪ T) := by
            calc
              ((stabFinset B).card : ℝ) *
                  (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T))
                  = ∑ _τ ∈ stabFinset B, ∑ σ ∈ stabFinset A,
                      tightMoment k (mapPairs σ S ∪ T) := by simp
              _ = ∑ τ ∈ stabFinset B, ∑ σ ∈ stabFinset A,
                    tightMoment k (mapPairs (σ * τ) S ∪ T) :=
                  sum_congr rfl fun τ hτ =>
                    (stabFinset_sum_mul_right (hHsub τ hτ)
                      (fun σ => tightMoment k (mapPairs σ S ∪ T))).symm
              _ = ∑ σ ∈ stabFinset A, ∑ τ ∈ stabFinset B,
                    tightMoment k (mapPairs (σ * τ) S ∪ T) := sum_comm
          calc
            ((stabFinset B).card : ℝ) * ((Bᶜ).card : ℝ) *
                (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T))
                = ((Bᶜ).card : ℝ) * (((stabFinset B).card : ℝ) *
                    (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T))) := by ring
            _ = ((Bᶜ).card : ℝ) *
                  (∑ σ ∈ stabFinset A, ∑ τ ∈ stabFinset B,
                    tightMoment k (mapPairs (σ * τ) S ∪ T)) := by rw [h1]
            _ = ∑ σ ∈ stabFinset A, ((Bᶜ).card : ℝ) *
                  (∑ τ ∈ stabFinset B, tightMoment k (mapPairs (σ * τ) S ∪ T)) := by
                rw [mul_sum]
            _ = ∑ σ ∈ stabFinset A, ((stabFinset B).card : ℝ) *
                  (∑ v ∈ Bᶜ, tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T)) := by
                refine sum_congr rfl fun σ _ => ?_
                have hinner : ∀ τ ∈ stabFinset B,
                    tightMoment k (mapPairs (σ * τ) S ∪ T) =
                      tightMoment k (insert (σ u, σ (τ w)) (mapPairs σ S') ∪ T) := by
                  intro τ hτ
                  have hτB : FixesSet B τ := mem_stabFinset.mp hτ
                  have hτu : τ u = u := hτB u (mem_insert_self u _)
                  have hτS' : mapPairs τ S' = S' :=
                    mapPairs_eq_self_of_fixes hτB
                      (fun x hx => mem_insert_of_mem (mem_union_right A hx))
                  have hmom_perm := hmom (mapPairs (σ * τ)⁻¹ T)
                  have hleft : tightMoment k (mapPairs (σ * τ) S ∪ T) =
                      tightMoment k (S ∪ mapPairs (σ * τ)⁻¹ T) := by
                    rw [← tightMoment_mapPairs k (σ * τ)⁻¹, mapPairs_union, ← mapPairs_mul,
                        inv_mul_cancel, mapPairs_one]
                  have hright : tightMoment k (insert (u, w) S' ∪ mapPairs (σ * τ)⁻¹ T) =
                      tightMoment k (mapPairs (σ * τ) (insert (u, w) S') ∪ T) := by
                    rw [← tightMoment_mapPairs k (σ * τ), mapPairs_union, ← mapPairs_mul,
                        mul_inv_cancel, mapPairs_one]
                  rw [hleft, hmom_perm, hright, mapPairs_insert, mapPairs_mul, hτS']
                  simp [hτu]
                rw [sum_congr rfl hinner]
                exact stab_orbit_sum hw_notB
                  (fun v => tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T))
            _ = ((stabFinset B).card : ℝ) *
                  (∑ σ ∈ stabFinset A,
                    ∑ v ∈ Bᶜ, tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T)) := by
                rw [mul_sum]
        have hcancel :
            ((Bᶜ).card : ℝ) * (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
              ∑ σ ∈ stabFinset A,
                ∑ v ∈ Bᶜ, tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T) := by
          apply mul_left_cancel₀ hH_ne
          simpa [mul_assoc] using hdouble
        rw [hcancel]
        have hrow_each : ∀ σ ∈ stabFinset A,
            (∑ v ∈ Bᶜ, tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T)) =
              tightMoment k (mapPairs σ S' ∪ T) -
                ∑ a ∈ Arem.attach, tightMoment k (mapPairs σ (insert (u, a.1) S') ∪ T) := by
          intro σ hσ
          have hσA : FixesSet A σ := mem_stabFinset.mp hσ
          have hcov_lt : (covered (mapPairs σ S' ∪ T)).card < 2 * k := by
            have h1 : (covered (mapPairs σ S' ∪ T)).card ≤
                (covered (mapPairs σ S')).card + (covered T).card := by
              rw [covered_union]
              exact card_union_le _ _
            have h2 : (covered (mapPairs σ S')).card ≤ 2 * S'.card := by
              rw [covered_mapPairs, card_image_of_injective _ σ.injective]
              exact covered_card_le S'
            have h3 : (covered T).card ≤ 2 * T.card := covered_card_le T
            omega
          have hrow_full :
              (∑ v : I, tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T)) =
                tightMoment k (mapPairs σ S' ∪ T) := by
            have hperm :
                (∑ v : I, tightMoment k (insert (σ u, σ v) (mapPairs σ S' ∪ T))) =
                  ∑ x : I, tightMoment k (insert (σ u, x) (mapPairs σ S' ∪ T)) :=
              Equiv.sum_comp σ (fun x => tightMoment k (insert (σ u, x) (mapPairs σ S' ∪ T)))
            have hrow := tightMoment_row_sum_of_covered hcard (mapPairs σ S' ∪ T) (σ u)
              (Or.inr hcov_lt)
            simpa only [insert_union] using hperm.trans hrow
          have hsplit := sum_add_sum_compl B
            (fun v => tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T))
          have hB_sum :
              (∑ v ∈ B, tightMoment k (insert (σ u, σ v) (mapPairs σ S') ∪ T)) =
                ∑ a ∈ Arem.attach, tightMoment k (mapPairs σ (insert (u, a.1) S') ∪ T) := by
            have hsub : Arem ⊆ B := fun a ha =>
              mem_insert_of_mem (mem_union_left _ (mem_sdiff.mp ha).1)
            rw [← sum_subset hsub]
            · rw [← sum_attach Arem]
              refine sum_congr rfl fun a _ => ?_
              have haA : a.1 ∈ A := (mem_sdiff.mp a.2).1
              rw [mapPairs_insert, hσA a.1 haA]
            · intro v hv hvnot
              have hv_in : v = u ∨ v ∈ covered S' := by
                simp only [B, mem_insert, mem_union] at hv
                rcases hv with rfl | hA | hcov
                · exact Or.inl rfl
                · by_cases hmem : v ∈ insert u (covered S')
                  · exact mem_insert.mp hmem
                  · exact absurd (mem_sdiff.mpr ⟨hA, hmem⟩) hvnot
                · exact Or.inr hcov
              rcases hv_in with rfl | hv_cov
              · rw [insert_union]
                exact tightMoment_loop k _ (σ v)
              · have hu_not : σ u ∉ covered (mapPairs σ S') := by
                  rw [covered_mapPairs, mem_image]
                  rintro ⟨x, hx, hxeq⟩
                  exact hu_free (σ.injective hxeq ▸ hx)
                have hv_in' : σ v ∈ covered (mapPairs σ S') := by
                  rw [covered_mapPairs]
                  exact mem_image_of_mem σ hv_cov
                have hnotM : ¬ IsMatching (insert (σ u, σ v) (mapPairs σ S') ∪ T) :=
                  fun hM => not_isMatching_insert_free_covered hu_not hv_in'
                    (isMatching_subset subset_union_left hM)
                unfold tightMoment
                rw [if_neg hnotM]
          linarith
        rw [sum_congr rfl hrow_each, sum_sub_distrib, sum_comm]
      have hdiv :
          (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
            ((∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S' ∪ T)) -
              ∑ a ∈ Arem.attach,
                ∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ (insert (u, a.1) S') ∪ T)) /
              ((Bᶜ).card : ℝ) := by
        rw [eq_div_iff hBc_ne, mul_comm]
        exact hstep
      rw [hdiv, hq0 T hT]
      have hsum_qa :
          (∑ a ∈ Arem.attach,
            ∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ (insert (u, a.1) S') ∪ T)) =
            ∑ R ∈ internalDeg A d,
              (∑ a ∈ Arem.attach, qa a.1 a.2 R) * tightMoment k (R ∪ T) := by
        calc
          ∑ a ∈ Arem.attach,
              ∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ (insert (u, a.1) S') ∪ T)
              = ∑ a ∈ Arem.attach, ∑ R ∈ internalDeg A d,
                  qa a.1 a.2 R * tightMoment k (R ∪ T) :=
                sum_congr rfl fun a _ => hqa a.1 a.2 T hT
          _ = ∑ R ∈ internalDeg A d, ∑ a ∈ Arem.attach,
                qa a.1 a.2 R * tightMoment k (R ∪ T) := sum_comm
          _ = ∑ R ∈ internalDeg A d,
                (∑ a ∈ Arem.attach, qa a.1 a.2 R) * tightMoment k (R ∪ T) :=
              sum_congr rfl fun R _ => by rw [sum_mul]
      rw [hsum_qa, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun R _ => ?_
      ring

/-- Each stabilizer orbit sum of degree at most `d` reduces to internal edges of `A` if `2 * d ≤ k`. -/
theorem orbit_internal_reduction {k d : ℕ}
    (hcard : Fintype.card I = 2 * k + 1) (hd : 2 * d ≤ k) (A : Finset I)
    (S : Finset (I × I)) (hS : S.card ≤ d) :
    ∃ q : Finset (I × I) → ℝ,
      ∀ T : Finset (I × I), T.card ≤ d →
        (∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T)) =
          ∑ R ∈ internalDeg A d, q R * tightMoment k (R ∪ T) := by
  by_cases hM : IsMatching S
  · exact orbit_internal_reduction_matching hcard hd A (covered S \ A).card S hM hS rfl
  · refine ⟨fun _ => 0, fun T _ => ?_⟩
    have hzero : ∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ S ∪ T) = 0 :=
      sum_eq_zero fun σ _ => by
        have hnot : ¬ IsMatching (mapPairs σ S ∪ T) := fun h =>
          hM ((isMatching_mapPairs σ S).mp (isMatching_subset subset_union_left h))
        unfold tightMoment
        rw [if_neg hnot]
    simp [hzero]

/-- Each `FixesSet A`-invariant polynomial of degree `d` reduces to internal edges of `A`. -/
theorem invariant_internal_reduction {k d : ℕ}
    (hcard : Fintype.card I = 2 * k + 1) (hd : 2 * d ≤ k) (A : Finset I)
    (T : Type*) [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ)
    (hS : ∀ i, (S i).card ≤ d)
    (hinv : ∀ σ : Equiv.Perm I, FixesSet A σ →
      ∀ U : Finset (I × I), U.card ≤ d →
        (∑ i : T, y i * tightMoment k (mapPairs σ (S i) ∪ U)) =
          ∑ i : T, y i * tightMoment k (S i ∪ U)) :
    ∃ b : Finset (I × I) → ℝ,
      ∀ U : Finset (I × I), U.card ≤ d →
        (∑ i : T, y i * tightMoment k (S i ∪ U)) =
          ∑ R ∈ internalDeg A d, b R * tightMoment k (R ∪ U) := by
  choose q hq using fun i : T => orbit_internal_reduction hcard hd A (S i) (hS i)
  have hstab_ne : ((stabFinset A).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (stabFinset_card_pos A))
  refine ⟨fun R => (∑ i : T, y i * q i R) / ((stabFinset A).card : ℝ), ?_⟩
  intro U hU
  have havg :
      ((stabFinset A).card : ℝ) * (∑ i : T, y i * tightMoment k (S i ∪ U)) =
        ∑ R ∈ internalDeg A d, (∑ i : T, y i * q i R) * tightMoment k (R ∪ U) := by
    calc
      ((stabFinset A).card : ℝ) * (∑ i : T, y i * tightMoment k (S i ∪ U))
          = ∑ _σ ∈ stabFinset A, ∑ i : T, y i * tightMoment k (S i ∪ U) := by simp
      _ = ∑ σ ∈ stabFinset A, ∑ i : T, y i * tightMoment k (mapPairs σ (S i) ∪ U) :=
          sum_congr rfl fun σ hσ => (hinv σ (mem_stabFinset.mp hσ) U hU).symm
      _ = ∑ i : T, ∑ σ ∈ stabFinset A, y i * tightMoment k (mapPairs σ (S i) ∪ U) := sum_comm
      _ = ∑ i : T, y i * ∑ σ ∈ stabFinset A, tightMoment k (mapPairs σ (S i) ∪ U) :=
          sum_congr rfl fun i _ => by rw [← mul_sum]
      _ = ∑ i : T, y i * ∑ R ∈ internalDeg A d, q i R * tightMoment k (R ∪ U) :=
          sum_congr rfl fun i _ => by rw [hq i U hU]
      _ = ∑ i : T, ∑ R ∈ internalDeg A d, (y i * q i R) * tightMoment k (R ∪ U) :=
          sum_congr rfl fun i _ => by
            rw [mul_sum]
            refine sum_congr rfl fun R _ => by ring
      _ = ∑ R ∈ internalDeg A d, ∑ i : T, (y i * q i R) * tightMoment k (R ∪ U) := sum_comm
      _ = ∑ R ∈ internalDeg A d, (∑ i : T, y i * q i R) * tightMoment k (R ∪ U) :=
          sum_congr rfl fun R _ => by rw [sum_mul]
  calc
    ∑ i : T, y i * tightMoment k (S i ∪ U)
        = (∑ R ∈ internalDeg A d, (∑ i : T, y i * q i R) * tightMoment k (R ∪ U)) /
            ((stabFinset A).card : ℝ) := by
          rw [eq_div_iff hstab_ne, mul_comm]
          exact havg
    _ = ∑ R ∈ internalDeg A d,
          ((∑ i : T, y i * q i R) / ((stabFinset A).card : ℝ)) * tightMoment k (R ∪ U) := by
        rw [sum_div]
        refine sum_congr rfl fun R _ => by ring

omit [Fintype I] in
private lemma covered_sub_matching_pair {M U : Finset (I × I)}
    (hMU : IsMatching (M ∪ U)) (hcov : covered U ⊆ covered M)
    {p : I × I} (hp : p ∈ M ∪ U) :
    ∃ q ∈ M, p = q ∨ p = (q.2, q.1) := by
  rcases mem_union.mp hp with hpM | hpU
  · exact ⟨p, hpM, Or.inl rfl⟩
  · have hp1 : p.1 ∈ covered M := hcov (mem_covered.mpr ⟨p.2, Or.inl hpU⟩)
    obtain ⟨w, hw | hw⟩ := mem_covered.mp hp1
    · refine ⟨(p.1, w), hw, ?_⟩
      exact hMU.2 p (mem_union_right M hpU) (p.1, w) (mem_union_left U hw) (Or.inl rfl)
    · refine ⟨(w, p.1), hw, ?_⟩
      exact hMU.2 p (mem_union_right M hpU) (w, p.1) (mem_union_left U hw) (Or.inr (Or.inl rfl))

omit [Fintype I] in
private lemma isMatching_union_of_covered_sub {M R₁ R₂ : Finset (I × I)}
    (hM : IsMatching M)
    (hcov₁ : covered R₁ ⊆ covered M) (hcov₂ : covered R₂ ⊆ covered M)
    (h₁ : IsMatching (M ∪ R₁)) (h₂ : IsMatching (M ∪ R₂)) :
    IsMatching (M ∪ R₁ ∪ R₂) := by
  have hrep : ∀ p ∈ M ∪ R₁ ∪ R₂, ∃ q ∈ M, p = q ∨ p = (q.2, q.1) := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact covered_sub_matching_pair h₁ hcov₁ hp1
    · exact covered_sub_matching_pair h₂ hcov₂ (mem_union_right M hp2)
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact h₁.1 p hp1
    · exact h₂.1 p (mem_union_right M hp2)
  · intro p hp q hq hsh
    obtain ⟨p', hp'M, hpp'⟩ := hrep p hp
    obtain ⟨q', hq'M, hqq'⟩ := hrep q hq
    have hsh' : p'.1 = q'.1 ∨ p'.1 = q'.2 ∨ p'.2 = q'.1 ∨ p'.2 = q'.2 := by
      rcases hpp' with rfl | rfl <;> rcases hqq' with rfl | rfl <;>
        rcases hsh with h | h | h | h <;> simp_all
    have hsame := hM.2 p' hp'M q' hq'M hsh'
    rcases p' with ⟨a, b⟩
    rcases q' with ⟨c, d⟩
    rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
    · rcases hpp' with rfl | rfl <;> rcases hqq' with rfl | rfl
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])
    · rcases hpp' with rfl | rfl <;> rcases hqq' with rfl | rfl
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])

/-- Sequential partner selection gives a nonnegative square moment on internal edges of `A ∪ covered M`. -/
theorem internal_psd_conditioned {k : ℕ}
    (hcard : Fintype.card I = 2 * k + 1) :
    ∀ n : ℕ, ∀ (M : Finset (I × I)) (A : Finset I),
      IsMatching M →
      (A \ covered M).card = n →
      (covered M).card / 2 + (A \ covered M).card ≤ k →
      ∀ (T : Type*) [Fintype T] (R : T → Finset (I × I)) (b : T → ℝ),
        (∀ i, covered (R i) ⊆ A ∪ covered M) →
        0 ≤ ∑ i : T, ∑ j : T, b i * b j * tightMoment k (M ∪ R i ∪ R j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M A hM hncard hbudget T _ R b hR
    by_cases hn : n = 0
    · have hAsub : A ⊆ covered M :=
        sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (hncard.trans hn))
      have hRcov : ∀ i : T, covered (R i) ⊆ covered M := fun i =>
        (hR i).trans (union_subset hAsub Subset.rfl)
      let ind : T → ℝ := fun i => if IsMatching (M ∪ R i) then 1 else 0
      have hterm : ∀ i j : T,
          tightMoment k (M ∪ R i ∪ R j) = tightMoment k M * ind i * ind j := by
        intro i j
        by_cases hi : IsMatching (M ∪ R i)
        · by_cases hj : IsMatching (M ∪ R j)
          · have hboth : IsMatching (M ∪ R i ∪ R j) :=
              isMatching_union_of_covered_sub hM (hRcov i) (hRcov j) hi hj
            have hcov_eq : covered (M ∪ R i ∪ R j) = covered M := by
              rw [covered_union, covered_union]
              exact subset_antisymm
                (union_subset (union_subset Subset.rfl (hRcov i)) (hRcov j))
                (subset_union_left.trans subset_union_left)
            unfold tightMoment
            simp only [ind, if_pos hboth, if_pos hM, if_pos hi, if_pos hj, hcov_eq, mul_one]
          · have hnot : ¬ IsMatching (M ∪ R i ∪ R j) := fun h =>
              hj (isMatching_subset
                (union_subset (subset_union_left.trans subset_union_left) subset_union_right) h)
            unfold tightMoment
            rw [if_neg hnot]
            simp [ind, hj]
        · have hnot : ¬ IsMatching (M ∪ R i ∪ R j) := fun h =>
            hi (isMatching_subset subset_union_left h)
          unfold tightMoment
          rw [if_neg hnot]
          simp [ind, hi]
      have hfact :
          (∑ i : T, ∑ j : T, b i * b j * tightMoment k (M ∪ R i ∪ R j)) =
            tightMoment k M * (∑ i : T, b i * ind i) ^ 2 := by
        calc
          ∑ i : T, ∑ j : T, b i * b j * tightMoment k (M ∪ R i ∪ R j)
              = ∑ i : T, ∑ j : T, tightMoment k M * (b i * ind i) * (b j * ind j) :=
                sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hterm i j]; ring
          _ = tightMoment k M * ∑ i : T, ∑ j : T, (b i * ind i) * (b j * ind j) := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ => by ring
          _ = tightMoment k M * (∑ i : T, b i * ind i) ^ 2 := by
              rw [sq, sum_mul_sum]
      rw [hfact]
      exact mul_nonneg (tightMoment_nonneg k M) (sq_nonneg _)
    · have hnonempty : (A \ covered M).Nonempty := card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hnonempty
      have huA : u ∈ A := (mem_sdiff.mp hu).1
      have huM : u ∉ covered M := (mem_sdiff.mp hu).2
      have hrow_each : ∀ i j : T,
          tightMoment k (M ∪ R i ∪ R j) =
            ∑ v : I, tightMoment k (insert (u, v) M ∪ R i ∪ R j) := by
        intro i j
        let U := M ∪ R i ∪ R j
        have hbound : u ∈ covered U ∨ (covered U).card < 2 * k := by
          by_cases huU : u ∈ covered U
          · exact Or.inl huU
          · right
            have hUsub : covered U ⊆ (A \ covered M).erase u ∪ covered M := by
              intro x hx
              have hx' : x ∈ A ∪ covered M := by
                have hUcov : covered U = covered M ∪ covered (R i) ∪ covered (R j) := by
                  simp [U, covered_union]
                rw [hUcov] at hx
                rcases mem_union.mp hx with h1 | h2
                · rcases mem_union.mp h1 with hM' | hRi
                  · exact mem_union_right A hM'
                  · exact hR i hRi
                · exact hR j h2
              by_cases hxM : x ∈ covered M
              · exact mem_union_right _ hxM
              · rcases mem_union.mp hx' with hxA | hxM'
                · refine mem_union_left _ (mem_erase.mpr ⟨fun hxu => huU (hxu ▸ hx), ?_⟩)
                  exact mem_sdiff.mpr ⟨hxA, hxM⟩
                · exact absurd hxM' hxM
            have hle1 : (covered U).card ≤ ((A \ covered M).erase u).card + (covered M).card :=
              (card_le_card hUsub).trans (card_union_le _ _)
            have hle2 : ((A \ covered M).erase u).card + 1 = (A \ covered M).card :=
              card_erase_add_one hu
            obtain ⟨r, hr⟩ := covered_card_even M hM
            omega
        have hrow := tightMoment_row_sum_of_covered hcard U u hbound
        rw [← hrow]
        refine sum_congr rfl fun v _ => ?_
        simp only [U, insert_union]
      have hswap :
          (∑ i : T, ∑ j : T, b i * b j * tightMoment k (M ∪ R i ∪ R j)) =
            ∑ v : I, ∑ i : T, ∑ j : T, b i * b j * tightMoment k (insert (u, v) M ∪ R i ∪ R j) := by
        calc
          ∑ i : T, ∑ j : T, b i * b j * tightMoment k (M ∪ R i ∪ R j)
              = ∑ i : T, ∑ j : T, ∑ v : I,
                  b i * b j * tightMoment k (insert (u, v) M ∪ R i ∪ R j) :=
                sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
                  rw [hrow_each i j, mul_sum]
          _ = ∑ i : T, ∑ v : I, ∑ j : T,
                b i * b j * tightMoment k (insert (u, v) M ∪ R i ∪ R j) :=
              sum_congr rfl fun i _ => sum_comm
          _ = ∑ v : I, ∑ i : T, ∑ j : T,
                b i * b j * tightMoment k (insert (u, v) M ∪ R i ∪ R j) := sum_comm
      rw [hswap]
      refine sum_nonneg fun v _ => ?_
      by_cases hv : v = u ∨ v ∈ covered M
      · have hnotM : ¬ IsMatching (insert (u, v) M) := by
          rcases hv with rfl | hvM
          · exact isMatching_insert_diag v M
          · exact not_isMatching_insert_free_covered huM hvM
        have hzero :
            (∑ i : T, ∑ j : T, b i * b j * tightMoment k (insert (u, v) M ∪ R i ∪ R j)) = 0 :=
          sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
            have hnot : ¬ IsMatching (insert (u, v) M ∪ R i ∪ R j) := fun h =>
              hnotM (isMatching_subset (subset_union_left.trans subset_union_left) h)
            unfold tightMoment
            rw [if_neg hnot]
            simp
        rw [hzero]
      · push_neg at hv
        let M' := insert (u, v) M
        have hM' : IsMatching M' := isMatching_insert_free hM (Ne.symm hv.1) huM hv.2
        have hcovM' : (covered M').card = (covered M).card + 2 := by
          rw [covered_insert,
              card_insert_of_not_mem (by simp [Ne.symm hv.1, huM]),
              card_insert_of_not_mem hv.2]
        have hsub_sdiff : A \ covered M' ⊆ (A \ covered M).erase u := by
          intro x hx
          rw [mem_sdiff] at hx
          rw [covered_insert] at hx
          refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hx.1, ?_⟩⟩
          · intro hxu
            subst hxu
            exact hx.2 (mem_insert_self _ _)
          · exact fun hxM => hx.2 (mem_insert_of_mem (mem_insert_of_mem hxM))
        have hcard_lt : (A \ covered M').card < n := by
          have h1 : (A \ covered M').card ≤ ((A \ covered M).erase u).card :=
            card_le_card hsub_sdiff
          have h2 : ((A \ covered M).erase u).card + 1 = (A \ covered M).card :=
            card_erase_add_one hu
          omega
        have hbudget' : (covered M').card / 2 + (A \ covered M').card ≤ k := by
          obtain ⟨r, hr⟩ := covered_card_even M hM
          omega
        have hR' : ∀ i : T, covered (R i) ⊆ A ∪ covered M' := fun i =>
          (hR i).trans (union_subset_union Subset.rfl (covered_subset (subset_insert (u, v) M)))
        exact ih (A \ covered M').card hcard_lt M' A hM' rfl hbudget' T R b hR'

/-- Each polynomial in internal edges of `A` has a nonnegative square moment if `A.card ≤ k`. -/
theorem internal_psd {k : ℕ}
    (hcard : Fintype.card I = 2 * k + 1) (A : Finset I) (hA : A.card ≤ k)
    (T : Type*) [Fintype T] (R : T → Finset (I × I)) (b : T → ℝ)
    (hR : ∀ i, covered (R i) ⊆ A) :
    0 ≤ ∑ i : T, ∑ j : T, b i * b j * tightMoment k (R i ∪ R j) := by
  have h := internal_psd_conditioned hcard A.card ∅ A isMatching_empty
    (by simp [covered]) (by simp [covered, hA]) T R b
    (fun i => by simpa [covered] using hR i)
  simpa only [empty_union] using h

/-- Each `FixesSet A`-invariant polynomial of degree `d` has a nonnegative square moment if `2 * d ≤ k` and `A.card ≤ k`. -/
theorem invariant_psd_of_card_le {k d : ℕ}
    (hcard : Fintype.card I = 2 * k + 1) (hd : 2 * d ≤ k)
    (A : Finset I) (hA : A.card ≤ k)
    (T : Type*) [Fintype T] (S : T → Finset (I × I)) (y : T → ℝ)
    (hS : ∀ i, (S i).card ≤ d)
    (hinv : ∀ σ : Equiv.Perm I, FixesSet A σ →
      ∀ U : Finset (I × I), U.card ≤ d →
        (∑ i : T, y i * tightMoment k (mapPairs σ (S i) ∪ U)) =
          ∑ i : T, y i * tightMoment k (S i ∪ U)) :
    0 ≤ ∑ i : T, ∑ j : T, y i * y j * tightMoment k (S i ∪ S j) := by
  obtain ⟨b, hb⟩ := invariant_internal_reduction hcard hd A T S y hS hinv
  have hquad :
      (∑ i : T, ∑ j : T, y i * y j * tightMoment k (S i ∪ S j)) =
        ∑ R₁ ∈ internalDeg A d, ∑ R₂ ∈ internalDeg A d,
          b R₁ * b R₂ * tightMoment k (R₁ ∪ R₂) := by
    calc
      ∑ i : T, ∑ j : T, y i * y j * tightMoment k (S i ∪ S j)
          = ∑ j : T, y j * ∑ i : T, y i * tightMoment k (S i ∪ S j) := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun i _ => by ring
      _ = ∑ j : T, y j * ∑ R₁ ∈ internalDeg A d, b R₁ * tightMoment k (R₁ ∪ S j) :=
          sum_congr rfl fun j _ => by rw [hb (S j) (hS j)]
      _ = ∑ R₁ ∈ internalDeg A d, b R₁ * ∑ j : T, y j * tightMoment k (S j ∪ R₁) := by
          calc
            ∑ j : T, y j * ∑ R₁ ∈ internalDeg A d, b R₁ * tightMoment k (R₁ ∪ S j)
                = ∑ j : T, ∑ R₁ ∈ internalDeg A d, y j * (b R₁ * tightMoment k (R₁ ∪ S j)) :=
                  sum_congr rfl fun j _ => mul_sum _ _ _
            _ = ∑ R₁ ∈ internalDeg A d, ∑ j : T, y j * (b R₁ * tightMoment k (R₁ ∪ S j)) :=
                sum_comm
            _ = ∑ R₁ ∈ internalDeg A d, b R₁ * ∑ j : T, y j * tightMoment k (S j ∪ R₁) :=
                sum_congr rfl fun R₁ _ => by
                  rw [mul_sum]
                  refine sum_congr rfl fun j _ => by rw [union_comm]; ring
      _ = ∑ R₁ ∈ internalDeg A d, b R₁ *
            ∑ R₂ ∈ internalDeg A d, b R₂ * tightMoment k (R₂ ∪ R₁) :=
          sum_congr rfl fun R₁ hR₁ => by
            rw [hb R₁ (mem_filter.mp hR₁).2.1]
      _ = ∑ R₁ ∈ internalDeg A d, ∑ R₂ ∈ internalDeg A d,
            b R₁ * b R₂ * tightMoment k (R₁ ∪ R₂) :=
          sum_congr rfl fun R₁ _ => by
            rw [mul_sum]
            refine sum_congr rfl fun R₂ _ => by rw [union_comm]; ring
  rw [hquad]
  have hpsd := internal_psd hcard A hA {R : Finset (I × I) // R ∈ internalDeg A d}
    (fun x => x.1) (fun x => b x.1) (fun x => (mem_filter.mp x.2).2.2)
  have hrew :
      (∑ x : {R : Finset (I × I) // R ∈ internalDeg A d},
        ∑ z : {R : Finset (I × I) // R ∈ internalDeg A d},
          b x.1 * b z.1 * tightMoment k (x.1 ∪ z.1)) =
        ∑ R₁ ∈ internalDeg A d, ∑ R₂ ∈ internalDeg A d,
          b R₁ * b R₂ * tightMoment k (R₁ ∪ R₂) := by
    symm
    rw [← sum_coe_sort (internalDeg A d)]
    refine sum_congr rfl fun x _ => ?_
    exact (sum_coe_sort (internalDeg A d) (fun R₂ => b x.1 * b R₂ * tightMoment k (x.1 ∪ R₂))).symm
  rwa [hrew] at hpsd

#print axioms orbit_internal_reduction
#print axioms invariant_internal_reduction
#print axioms internal_psd
#print axioms invariant_psd_of_card_le

end
end MatchingInvariant
