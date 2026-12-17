import TerminalChains

/-!
# Lower bounds on `freeCut`

The cut bounds on the free vertices use symmetry, row sums, entry bounds and zero blocks.
-/

namespace TerminalChains
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total weight of `X` on pairs of free vertices that have different colors. -/
def freeCut (S : Finset (V × V)) (X : V → V → ℝ) (f : V → Bool) : ℝ :=
  ∑ u ∈ free S univ, ∑ v ∈ (free S univ).filter (fun v => f u ≠ f v), X u v

private lemma freeCut_eq_two_mul_sub
    {S : Finset (V × V)} (f : V → Bool) {X : V → V → ℝ} (b : Bool)
    (hs : ∀ u v, X u v = X v u)
    (hr : ∀ u ∈ free S univ, ∑ v ∈ free S univ, X u v = 1) :
    let D := (free S univ).filter (fun v => f v ≠ b)
    freeCut S X f = 2 * ((D.card : ℝ) - ∑ u ∈ D, ∑ v ∈ D, X u v) := by
  set U := free S univ
  set D := U.filter (fun v => f v ≠ b)
  set C := U.filter (fun v => ¬ f v ≠ b)
  have hsplit : ∀ g : V → ℝ, ∑ u ∈ U, g u = (∑ u ∈ D, g u) + ∑ u ∈ C, g u := fun g =>
    (sum_filter_add_sum_filter_not U (fun v => f v ≠ b) g).symm
  have hD_part :
      ∑ u ∈ D, ∑ v ∈ U.filter (fun v => f u ≠ f v), X u v = ∑ u ∈ D, ∑ v ∈ C, X u v := by
    refine sum_congr rfl fun u hu => ?_
    have hfu : f u ≠ b := (mem_filter.mp hu).2
    congr 1
    ext v
    simp only [C, mem_filter]
    constructor <;> rintro ⟨hv, h⟩ <;> refine ⟨hv, ?_⟩
    · intro hfv
      cases h1 : f u <;> cases h2 : f v <;> cases h3 : b <;> simp_all
    · cases h1 : f u <;> cases h2 : f v <;> cases h3 : b <;> simp_all
  have hC_part :
      ∑ u ∈ C, ∑ v ∈ U.filter (fun v => f u ≠ f v), X u v = ∑ u ∈ C, ∑ v ∈ D, X u v := by
    refine sum_congr rfl fun u hu => ?_
    have hfu : ¬ f u ≠ b := (mem_filter.mp hu).2
    congr 1
    ext v
    simp only [D, mem_filter]
    constructor <;> rintro ⟨hv, h⟩ <;> refine ⟨hv, ?_⟩
    · cases h1 : f u <;> cases h2 : f v <;> cases h3 : b <;> simp_all
    · cases h1 : f u <;> cases h2 : f v <;> cases h3 : b <;> simp_all
  have hsym_sum : ∑ u ∈ C, ∑ v ∈ D, X u v = ∑ u ∈ D, ∑ v ∈ C, X u v := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => hs v u
  have hcut : freeCut S X f = 2 * ∑ u ∈ D, ∑ v ∈ C, X u v := by
    unfold freeCut
    change ∑ u ∈ U, ∑ v ∈ U.filter (fun v => f u ≠ f v), X u v = _
    rw [hsplit, hD_part, hC_part, hsym_sum]
    ring
  have hrow : ∀ u ∈ D, ∑ v ∈ C, X u v = 1 - ∑ v ∈ D, X u v := by
    intro u hu
    have huU : u ∈ U := (mem_filter.mp hu).1
    have h1 := hr u huU
    rw [hsplit (X u)] at h1
    linarith
  have hcross : ∑ u ∈ D, ∑ v ∈ C, X u v = (D.card : ℝ) - ∑ u ∈ D, ∑ v ∈ D, X u v := by
    calc
      ∑ u ∈ D, ∑ v ∈ C, X u v = ∑ u ∈ D, (1 - ∑ v ∈ D, X u v) := sum_congr rfl hrow
      _ = (∑ _u ∈ D, (1 : ℝ)) - ∑ u ∈ D, ∑ v ∈ D, X u v := sum_sub_distrib
      _ = (D.card : ℝ) - ∑ u ∈ D, ∑ v ∈ D, X u v := by simp
  rw [hcut, hcross]

private lemma four_mul_sum_le
    {S : Finset (V × V)} (f : V → Bool) {X : V → V → ℝ} (b : Bool) {N : ℕ}
    (hx : ∀ u ∈ free S univ, ∀ v ∈ free S univ, 4 * (N : ℝ) * X u v ≤ 3) :
    let D := (free S univ).filter (fun v => f v ≠ b)
    4 * (N : ℝ) * ∑ u ∈ D, ∑ v ∈ D, X u v ≤ 3 * (D.card : ℝ) ^ 2 := by
  set D := (free S univ).filter (fun v => f v ≠ b)
  calc
    4 * (N : ℝ) * ∑ u ∈ D, ∑ v ∈ D, X u v
        = ∑ u ∈ D, ∑ v ∈ D, 4 * (N : ℝ) * X u v := by
          simp_rw [mul_sum]
    _ ≤ ∑ _u ∈ D, ∑ _v ∈ D, (3 : ℝ) := by
          refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
          exact hx u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    _ = 3 * (D.card : ℝ) ^ 2 := by
          simp [sq]
          ring

private lemma freeCut_ge_four_of_card_ge_three
    {S : Finset (V × V)} {f : V → Bool} {X : V → V → ℝ} {b : Bool} {N : ℕ}
    (hN : 12 ≤ N)
    (hD : ((free S univ).filter (fun v => f v ≠ b)).card ≤ N + 1)
    (hs : ∀ u v, X u v = X v u)
    (hr : ∀ u ∈ free S univ, ∑ v ∈ free S univ, X u v = 1)
    (hx : ∀ u ∈ free S univ, ∀ v ∈ free S univ, 4 * (N : ℝ) * X u v ≤ 3)
    (h3 : 3 ≤ ((free S univ).filter (fun v => f v ≠ b)).card) :
    4 ≤ freeCut S X f := by
  set D := (free S univ).filter (fun v => f v ≠ b)
  have hcut := freeCut_eq_two_mul_sub f b hs hr
  have hsq := four_mul_sum_le f b hx
  have hNR : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hDR : (D.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hD
  have h3R : (3 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast h3
  have hprod1 : 0 ≤ ((D.card : ℝ) - 3) * ((N : ℝ) + 1 - (D.card : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hprod2 : 0 ≤ ((N : ℝ) - 12) * (D.card : ℝ) :=
    mul_nonneg (by linarith) (by linarith)
  have hquad : 8 * (N : ℝ) ≤ 4 * (N : ℝ) * (D.card : ℝ) - 3 * (D.card : ℝ) ^ 2 := by
    linarith
  have hscaled : 2 * (N : ℝ) * 4 ≤ 2 * (N : ℝ) * freeCut S X f := by
    have heq : 2 * (N : ℝ) * freeCut S X f =
        4 * (N : ℝ) * (D.card : ℝ) - 4 * (N : ℝ) * ∑ u ∈ D, ∑ v ∈ D, X u v := by
      rw [hcut]
      ring
    linarith
  exact le_of_mul_le_mul_left hscaled (by linarith)

private lemma freeCut_ge_two_of_nonempty
    {τ : V → V} {S : Finset (V × V)} {f : V → Bool} {X : V → V → ℝ} {b : Bool} {N : ℕ}
    (hN : 12 ≤ N)
    (hD : ((free S univ).filter (fun v => f v ≠ b)).card ≤ N + 1)
    (hs : ∀ u v, X u v = X v u)
    (hr : ∀ u ∈ free S univ, ∑ v ∈ free S univ, X u v = 1)
    (hx : ∀ u ∈ free S univ, ∀ v ∈ free S univ, 4 * (N : ℝ) * X u v ≤ 3)
    (hzero : ∀ u ∈ free S univ, ∀ v ∈ free S univ,
      part τ S u = part τ S v ∨ (part τ S u ∉ pairs τ S ∧ part τ S v ∉ pairs τ S) → X u v = 0)
    (hne : ((free S univ).filter (fun v => f v ≠ b)).Nonempty) :
    2 ≤ freeCut S X f := by
  set D := (free S univ).filter (fun v => f v ≠ b)
  have hpos : 1 ≤ D.card := hne.card_pos
  by_cases h1 : D.card = 1
  · obtain ⟨u, huD⟩ := card_eq_one.mp h1
    have hu : u ∈ free S univ := by
      have hmem : u ∈ D := by rw [huD]; exact mem_singleton_self u
      exact (mem_filter.mp hmem).1
    have hdiag : X u u = 0 := hzero u hu u hu (Or.inl rfl)
    have hcut := freeCut_eq_two_mul_sub f b hs hr
    change freeCut S X f = 2 * ((D.card : ℝ) - ∑ x ∈ D, ∑ y ∈ D, X x y) at hcut
    rw [hcut, huD]
    simp [hdiag]
  · by_cases h2 : D.card = 2
    · have hcut := freeCut_eq_two_mul_sub f b hs hr
      have hsq := four_mul_sum_le f b hx
      have hNR : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2R : (D.card : ℝ) = 2 := by exact_mod_cast h2
      have hscaled : 2 * (N : ℝ) * 2 ≤ 2 * (N : ℝ) * freeCut S X f := by
        have heq : 2 * (N : ℝ) * freeCut S X f =
            4 * (N : ℝ) * (D.card : ℝ) - 4 * (N : ℝ) * ∑ u ∈ D, ∑ v ∈ D, X u v := by
          rw [hcut]
          ring
        dsimp only at hsq
        rw [h2R] at heq hsq
        linarith
      exact le_of_mul_le_mul_left hscaled (by linarith)
    · have h3 : 3 ≤ D.card := by omega
      have h4 := freeCut_ge_four_of_card_ge_three hN hD hs hr hx h3
      linarith

private lemma freeCut_ge_four_of_respects_card_two
    {τ : V → V} {S : Finset (V × V)} {f : V → Bool} {X : V → V → ℝ} {b : Bool}
    (hs : ∀ u v, X u v = X v u)
    (hr : ∀ u ∈ free S univ, ∑ v ∈ free S univ, X u v = 1)
    (hzero : ∀ u ∈ free S univ, ∀ v ∈ free S univ,
      part τ S u = part τ S v ∨ (part τ S u ∉ pairs τ S ∧ part τ S v ∉ pairs τ S) → X u v = 0)
    (hfree : ∀ B ∈ pairs τ S, (free S B).card = 2)
    (hf : Respects τ S f)
    (h2 : ((free S univ).filter (fun v => f v ≠ b)).card = 2) :
    4 ≤ freeCut S X f := by
  set D := (free S univ).filter (fun v => f v ≠ b)
  have hpair : ∀ x ∈ D, ∀ y ∈ D, part τ S x ∈ pairs τ S → part τ S x = part τ S y := by
    intro x hx y hy hxP
    have hfx : f x ≠ b := (mem_filter.mp hx).2
    have hsub : free S (part τ S x) ⊆ D := by
      intro w hw
      have hw' := mem_sdiff.mp hw
      have hwU : w ∈ free S univ := mem_sdiff.mpr ⟨mem_univ w, hw'.2⟩
      have hlink : Linked τ S x w := mem_part.mp hw'.1
      have hfw : f w ≠ b := by
        rw [← hlink f hf]
        exact hfx
      exact mem_filter.mpr ⟨hwU, hfw⟩
    have heq : free S (part τ S x) = D :=
      eq_of_subset_of_card_le hsub (by rw [hfree (part τ S x) hxP, h2])
    have hyB : y ∈ part τ S x := by
      have hyF : y ∈ free S (part τ S x) := heq.symm ▸ hy
      exact (mem_sdiff.mp hyF).1
    exact part_eq.mpr (mem_part.mp hyB)
  have hsum_zero : ∑ u ∈ D, ∑ v ∈ D, X u v = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have huU : u ∈ free S univ := (mem_filter.mp hu).1
    have hvU : v ∈ free S univ := (mem_filter.mp hv).1
    refine hzero u huU v hvU ?_
    by_cases h : part τ S u = part τ S v
    · exact Or.inl h
    · exact Or.inr ⟨fun huP => h (hpair u hu v hv huP), fun hvP => h (hpair v hv u hu hvP).symm⟩
  have hcut := freeCut_eq_two_mul_sub f b hs hr
  change freeCut S X f = 2 * ((D.card : ℝ) - ∑ u ∈ D, ∑ v ∈ D, X u v) at hcut
  have h2R : (D.card : ℝ) = 2 := by exact_mod_cast h2
  rw [hcut, hsum_zero, h2R]
  norm_num

/-- Lower bounds on `freeCut` from the size of the defect set `D`. -/
theorem freeCut_bounds
    {τ : V → V} {S : Finset (V × V)} {f : V → Bool} {X : V → V → ℝ} {b : Bool} {N : ℕ}
    (hN : 12 ≤ N)
    (hD : ((free S univ).filter (fun v => f v ≠ b)).card ≤ N + 1)
    (hn : ∀ u v, 0 ≤ X u v)
    (hs : ∀ u v, X u v = X v u)
    (hr : ∀ u ∈ free S univ, ∑ v ∈ free S univ, X u v = 1)
    (hx : ∀ u ∈ free S univ, ∀ v ∈ free S univ, 4 * (N : ℝ) * X u v ≤ 3)
    (hzero : ∀ u ∈ free S univ, ∀ v ∈ free S univ,
      part τ S u = part τ S v ∨ (part τ S u ∉ pairs τ S ∧ part τ S v ∉ pairs τ S) → X u v = 0)
    (hfree : ∀ B ∈ pairs τ S, (free S B).card = 2) :
    let U := free S univ
    let D := U.filter (fun v => f v ≠ b)
    (D.Nonempty → 2 ≤ freeCut S X f) ∧
    (3 ≤ D.card → 4 ≤ freeCut S X f) ∧
    (Respects τ S f → D.card = 2 → 4 ≤ freeCut S X f) := by
  have _ := hn
  exact ⟨freeCut_ge_two_of_nonempty hN hD hs hr hx hzero,
    freeCut_ge_four_of_card_ge_three hN hD hs hr hx,
    freeCut_ge_four_of_respects_card_two hs hr hzero hfree⟩

#print axioms freeCut_bounds

end TerminalChains
