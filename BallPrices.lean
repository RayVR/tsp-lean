import PairedPrices
import SupportClosure

/-!
# Disjoint metric balls

Separated metric balls give a lower bound for each subtour-feasible point.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- If the distance for each pair bounds the sum of its radii, the lower bound is two times the total radius. -/
theorem SubtourFeasible.ball_prices {J : Type} [DecidableEq J]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (d : V → V → ℕ)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (A : Finset J) (ha : 2 ≤ A.card)
    (center : J → V) (radius : J → ℝ)
    (hr : ∀ i ∈ A, 0 ≤ radius i)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      radius i + radius j ≤ d (center i) (center j)) :
    2 * (∑ i ∈ A, radius i) ≤
      objective (fun a b ↦ (d a b : ℝ)) x := by
  let f (i : J) (v : V) : ℝ := max 0 (radius i - d (center i) v)
  let active (v : V) := A.filter fun i ↦ 0 < f i v
  have hfnonneg (i : J) (v : V) : 0 ≤ f i v := le_max_left _ _
  have hdist (a u v : V) : |(d a u : ℝ) - d a v| ≤ d u v := by
    rw [abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add] <;> norm_cast
    · rw [add_comm, hs u v]
      exact ht a v u
    · rw [add_comm]
      exact ht a u v
  have hflip (i : J) (u v : V) : |f i u - f i v| ≤ d u v := by
    calc
      |f i u - f i v| ≤
          |(radius i - d (center i) u) - (radius i - d (center i) v)| := by
        change |max (0 : ℝ) (radius i - d (center i) u) -
          max 0 (radius i - d (center i) v)| ≤ _
        simpa only [max_comm] using abs_max_sub_max_le_abs
          (radius i - (d (center i) u : ℝ)) (radius i - d (center i) v) 0
      _ = |(d (center i) u : ℝ) - d (center i) v| := by
        rw [show (radius i - (d (center i) u : ℝ)) -
          (radius i - d (center i) v) =
            (d (center i) v : ℝ) - d (center i) u by ring, abs_sub_comm]
      _ ≤ d u v := hdist _ _ _
  have hactive (v : V) : (active v).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [active, Finset.mem_filter] at hi hj
    by_cases hij : i = j
    · exact hij
    have hri : (d (center i) v : ℝ) < radius i := by
      dsimp [f] at hi
      rw [lt_max_iff] at hi
      rcases hi.2 with h | h
      · linarith
      · linarith
    have hrj : (d (center j) v : ℝ) < radius j := by
      dsimp [f] at hj
      rw [lt_max_iff] at hj
      rcases hj.2 with h | h
      · linarith
      · linarith
    have htri₁ := ht (center i) v (center j)
    have htri₂ := hs v (center j)
    have hseparate := hsep i hi.1 j hj.1 hij
    rw [htri₂] at htri₁
    have htriR : (d (center i) (center j) : ℝ) ≤
        d (center i) v + d (center j) v := by
      exact_mod_cast htri₁
    linarith
  have hzero {i : J} {v : V} (hiA : i ∈ A) (hi : i ∉ active v) : f i v = 0 := by
    simp only [active, Finset.mem_filter, hiA, true_and, not_lt] at hi
    exact le_antisymm hi (hfnonneg i v)
  have hmass (v : V) {i : J} (hi : active v = {i}) :
      (∑ k ∈ A, f k v) = f i v := by
    have hiA : i ∈ A := (Finset.mem_filter.mp (by rw [hi]; simp : i ∈ active v)).1
    apply Finset.sum_eq_single_of_mem i hiA
    intro j hjA hji
    apply hzero hjA
    rw [hi]
    simp [hji]
  have hempty (v : V) (hv : active v = ∅) :
      (∑ i ∈ A, f i v) = 0 := by
    apply Finset.sum_eq_zero
    intro i hiA
    apply hzero hiA
    rw [hv]
    simp
  have hvariation (u v : V) :
      (∑ i ∈ A, |f i u - f i v|) ≤
        (∑ i ∈ A, f i u) + ∑ i ∈ A, f i v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    exact (abs_sub_le_iff.mpr ⟨by linarith [hfnonneg i u, hfnonneg i v],
      by linarith [hfnonneg i u, hfnonneg i v]⟩)
  have hpoint (u v : V) : (∑ i ∈ A, |f i u - f i v|) ≤ d u v := by
    rcases Finset.eq_empty_or_nonempty (active u) with hu | hu
    · rcases Finset.eq_empty_or_nonempty (active v) with hv | hv
      · have hmu := hempty u hu
        have hmv := hempty v hv
        have hz := hvariation u v
        rw [hmu, hmv] at hz
        have hnon : (0 : ℝ) ≤ d u v := Nat.cast_nonneg _
        linarith
      · obtain ⟨j, hj⟩ := hv
        have hvj : active v = {j} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hj, fun k hk ↦ (Finset.card_le_one.mp (hactive v) k hk j hj)⟩
        have hmu := hempty u hu
        have hmv := hmass v hvj
        have hz := hvariation u v
        rw [hmu, hmv, zero_add] at hz
        have hjA := (Finset.mem_filter.mp hj).1
        have hju : f j u = 0 := hzero hjA (by rw [hu]; simp)
        exact hz.trans (by simpa [hju, abs_of_nonneg (hfnonneg j v)] using hflip j u v)
    · obtain ⟨i, hi⟩ := hu
      have hui : active u = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun k hk ↦ (Finset.card_le_one.mp (hactive u) k hk i hi)⟩
      rcases Finset.eq_empty_or_nonempty (active v) with hv | hv
      · have hmu := hmass u hui
        have hmv := hempty v hv
        have hz := hvariation u v
        rw [hmu, hmv, add_zero] at hz
        have hiA := (Finset.mem_filter.mp hi).1
        have hiv : f i v = 0 := hzero hiA (by rw [hv]; simp)
        exact hz.trans (by simpa [hiv, abs_of_nonneg (hfnonneg i u)] using hflip i u v)
      · obtain ⟨j, hj⟩ := hv
        have hvj : active v = {j} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hj, fun k hk ↦ (Finset.card_le_one.mp (hactive v) k hk j hj)⟩
        by_cases hij : i = j
        · subst j
          have hiA := (Finset.mem_filter.mp hi).1
          rw [Finset.sum_eq_single_of_mem i hiA]
          · exact hflip i u v
          · intro k hkA hki
            have hku : f k u = 0 := hzero hkA (by rw [hui]; simp [hki])
            have hkv : f k v = 0 := hzero hkA (by rw [hvj]; simp [hki])
            simp [hku, hkv]
        · have hiA := (Finset.mem_filter.mp hi).1
          have hjA := (Finset.mem_filter.mp hj).1
          have hfi : f i u = radius i - d (center i) u := by
            have hpos := (Finset.mem_filter.mp hi).2
            dsimp [f] at hpos ⊢
            have harg : 0 < radius i - (d (center i) u : ℝ) :=
              (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
            rw [max_eq_right harg.le]
          have hfj : f j v = radius j - d (center j) v := by
            have hpos := (Finset.mem_filter.mp hj).2
            dsimp [f] at hpos ⊢
            have harg : 0 < radius j - (d (center j) v : ℝ) :=
              (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
            rw [max_eq_right harg.le]
          have htri₁ := ht (center i) u (center j)
          have htri₂ := ht u v (center j)
          have hsym := hs v (center j)
          have hsij := hsep i hiA j hjA hij
          have htriR₁ : (d (center i) (center j) : ℝ) ≤
              d (center i) u + d u (center j) := by exact_mod_cast htri₁
          have htriR₂ : (d u (center j) : ℝ) ≤ d u v + d (center j) v := by
            rw [← hsym]
            exact_mod_cast htri₂
          have hsum : f i u + f j v ≤ (d u v : ℝ) := by
            rw [hfi, hfj]
            linarith
          have hmu := hmass u hui
          have hmv := hmass v hvj
          have hz := hvariation u v
          rw [hmu, hmv] at hz
          exact hz.trans hsum
  have hlower (i : J) (hi : i ∈ A) :
      2 * radius i ≤ objective (fun u v ↦ |f i u - f i v|) x := by
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne ha i
    have hci : f i (center i) = radius i := by simp [f, hd, hr i hi]
    have hcj : f i (center j) = 0 := by
      have hsij := hsep i hi j hj (Ne.symm hji)
      simp only [f]
      rw [max_eq_left]
      norm_cast
      linarith [hr j hj]
    have h := hx.span (f i) (center j) (center i)
    simpa [hci, hcj] using h
  have hsum := Finset.sum_le_sum fun i hi ↦ hlower i hi
  rw [← Finset.mul_sum] at hsum
  calc
    2 * (∑ i ∈ A, radius i) ≤
        ∑ i ∈ A, objective (fun u v ↦ |f i u - f i v|) x := hsum
    _ = objective (fun u v ↦ ∑ i ∈ A, |f i u - f i v|) x := by
      rw [objective_sum]
    _ ≤ objective (fun a b ↦ (d a b : ℝ)) x :=
      HalfCuts.objective_mono hx hpoint

#print axioms SubtourFeasible.ball_prices

end

end FractionalCuts
